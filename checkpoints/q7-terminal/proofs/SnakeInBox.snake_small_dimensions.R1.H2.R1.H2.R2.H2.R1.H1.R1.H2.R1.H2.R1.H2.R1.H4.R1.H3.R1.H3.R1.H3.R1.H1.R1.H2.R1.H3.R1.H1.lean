import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 11545744547843)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004)) (.fork (leaf 4342025) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4342029)) (.fork (leaf 25839664226311) (.fork (leaf 668530540958600925356459376646) (leaf 4260111))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 31339638366229) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4260119) (leaf 4342039)) (.fork (leaf 84114854322197) (.fork (leaf 48932092846089) (leaf 35737953378329)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 57728185999399) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (leaf 61026049810471))) (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4210995) (leaf 64325255864341)) (.fork (leaf 99509627953173) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4243765) (leaf 4276533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (leaf 100609542250547))) (.fork (.fork (leaf 35738356228151) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4227385) (leaf 4260153)))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188)) (.fork (leaf 802244386511814693861076803650) (.fork (leaf 4227397) (leaf 4342085)))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4342087)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4211027) (.fork (leaf 4342099) (leaf 64327135158293)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4342101) (leaf 52232641470535)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 52233044189211)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690034775) (.fork (leaf 53332690001951) (leaf 53332690051153)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801348558915) (.fork (leaf 124802288115811) (leaf 124801482776643)))) (.fork (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801067) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 906244044492244896076461097006) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914934)))) (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4571527) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 101716973527189)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119307280490633) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 87421577519247) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4489631) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (.fork (leaf 105015642841239) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 103915996946589) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 4473285) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4489679)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506063) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 1153826010967304756176192946258) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034913940)))) (.fork (.fork (leaf 136905641107669) (leaf 4424149)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4587989)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109, 97, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4522455) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610245066907) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555237) (leaf 4588005)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (.fork (leaf 131407546245347) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 131407411798191)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 141304224751861) (leaf 4588021)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4432411) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 117107719839761) (leaf 118207231483921))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 137998977949721)) (.fork (leaf 99517815234611) (.fork (leaf 118209513185331) (leaf 138000722780211)))) (.fork (.fork (leaf 117110135758901) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 11275493416) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13422362691)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 116562057658446)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2629643)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3121291))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3596427) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842187) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20200947728) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23019520016) (leaf 24764350480)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 41 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 26106527760)) (.fork (leaf 27448705040) (leaf 28925100048))) (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696))))) (.fork (.fork (.fork (leaf 31475236880) (leaf 33891155984)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3596435)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 1 1 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3121315)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4136995)))) (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 23690805288)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 33891401774)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22885597236)))) (.fork (.fork (leaf 23019814964) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 27448999988) (leaf 27851653172)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (leaf 31609749556)) (.fork (leaf 33891450932) (.fork (leaf 18322292800) (leaf 19932905536)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 14 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 42 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28522840128) (leaf 29328146496))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 33891549248) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2629827)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3121219)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3579971) (leaf 3596483)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3842243) (.fork (leaf 4137027) (leaf 4137155)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩,⟨(endpointC h 32 1 41 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25570148428) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 30670422092) (leaf 33891647564))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30670438478) (leaf 30938873934)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 20738375764))) (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 27449262164) (leaf 28523003988)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 46843117578)) (.fork (leaf 8176315) (.fork (leaf 8471527) (leaf 8766475)))) (.fork (.fork (leaf 9061423) (leaf 47380054034)) (.fork (leaf 76781609667) (.fork (leaf 9667705) (leaf 9962653))))) (.fork (.fork (.fork (leaf 10257601) (leaf 10552549)) (.fork (leaf 10847497) (.fork (leaf 48185458718) (leaf 91413127887)))) (.fork (.fork (leaf 11453779) (leaf 48453926946)) (.fork (leaf 96379790035) (.fork (leaf 48588161060) (leaf 12060061)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(missingC h 4 (by decide))⟩,⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide)),⟨(missingC h 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),(missingC h 16 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98930238165) (leaf 12355009)) (.fork (leaf 12371395) (leaf 12649957))) (.fork (.fork (leaf 12666343) (leaf 48990863402)) (.fork (leaf 12961291) (.fork (leaf 106178880219) (leaf 13256239))))) (.fork (.fork (.fork (leaf 13551187) (leaf 49393565744)) (.fork (leaf 113561756385) (.fork (leaf 14157469) (leaf 14452417)))) (.fork (.fork (leaf 14747365) (leaf 15042313)) (.fork (leaf 50064736314) (.fork (leaf 125777060587) (leaf 15648595)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),(missingC h 20 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide)),(missingC h 23 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide))⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15943543) (leaf 16238491)) (.fork (leaf 50601672770) (.fork (leaf 135576150771) (leaf 16844773)))) (.fork (.fork (leaf 50870140998) (leaf 17139721)) (.fork (leaf 140542812919) (.fork (leaf 51004375112) (leaf 142959026937))))) (.fork (.fork (.fork (leaf 143093261049) (leaf 17746003)) (.fork (leaf 17762389) (.fork (leaf 18040951) (leaf 18057337)))) (.fork (.fork (leaf 18335899) (leaf 18352285)) (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 51675545682)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 34 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide)),⟨(missingC h 35 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(missingC h 40 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18942181) (leaf 155174331139)) (.fork (leaf 19237129) (leaf 19532077))) (.fork (.fork (leaf 19827025) (leaf 52212482138)) (.fork (leaf 164973421323) (.fork (leaf 52346716252) (leaf 167523869453))))) (.fork (.fork (.fork (leaf 20744641) (leaf 21039589)) (.fork (leaf 21334537) (.fork (leaf 52883652708) (leaf 177322959637)))) (.fork (.fork (leaf 21940819) (leaf 53152120936)) (.fork (leaf 22235767) (.fork (leaf 182289621785) (leaf 53286355050)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide)),(missingC h 44 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide)),⟨(missingC h 45 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide)),⟨(missingC h 49 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide)),(missingC h 51 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),(missingC h 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 184705835803) (leaf 184840069915)) (.fork (leaf 53420589164) (.fork (leaf 187256283933) (leaf 187390518045)))) (.fork (.fork (leaf 53554823278) (leaf 23169769)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩,⟨(missingC h 53 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩⟩⟩,⟨⟨(missingC h 54 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(missingC h 58 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004)) (.fork (leaf 4342025) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 663578176264681548157429039108) (leaf 4342029)) (.fork (leaf 25839664226311) (.fork (leaf 668530540958600925356459376646) (leaf 4260111))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 31339638366229) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4260119) (leaf 4342039)) (.fork (leaf 84114854322197) (.fork (leaf 48932092846089) (leaf 35737953378329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4358437) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 57728185999399) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 57728185999397) (leaf 57727112224777)) (.fork (leaf 57728185999369) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (leaf 61026049810471))) (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363))))) (.fork (.fork (.fork (leaf 4210995) (leaf 64325255864341)) (.fork (leaf 99509627953173) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4243765) (leaf 4276533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (leaf 100609542250547))) (.fork (.fork (leaf 35738356228151) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4227385) (leaf 4260153)))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4211007) (leaf 4358463)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 802244386511778662864833232900) (leaf 802244385921482852506127581188)) (.fork (leaf 802244386511814693861076803650) (.fork (leaf 4227397) (leaf 4342085)))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4342087)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4211027) (.fork (leaf 4342099) (leaf 64327135158293)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4342101) (leaf 52232641470535)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348821)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 52233044189211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690034775) (.fork (leaf 53332690001951) (leaf 53332690051153)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801348558915) (.fork (leaf 124802288115811) (leaf 124801482776643)))) (.fork (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801067) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 69826572574827) (leaf 62129856929839))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 906244044492244896076461097006) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (.fork (leaf 65427854778423) (leaf 926053502972490749277473914934)))) (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4571527) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 101716973527189)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119307280490633) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779))) (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 87421577519247) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4489631) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 101717107876007) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 134702322573461)))) (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4571573) (.fork (leaf 105015642841239) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 103915996946589) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 4473285) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (leaf 128107132035209)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (.fork (leaf 4407759) (leaf 4489679)))))) (.fork (.fork (.fork (.fork (leaf 4506063) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 1153826010967304756176192946258) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034913940)))) (.fork (.fork (leaf 136905641107669) (leaf 4424149)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4587989)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4522455) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 122610245066907) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555237) (leaf 4588005)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4456935) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (.fork (leaf 131407546245347) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 131407411798191)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 4530727) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 134706483601589) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 141304224751861) (leaf 4588021)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310421687)) (.fork (leaf 140204310192311) (leaf 141304358969591))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857083)))))) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 141304358985919) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4432411) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 117107719839761) (leaf 118207231483921))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 137998977949721)) (.fork (leaf 99517815234611) (.fork (leaf 118209513185331) (leaf 138000722780211)))) (.fork (.fork (leaf 117110135758901) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 11275493416) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14228414548)) (.fork (leaf 98967321215016) (.fork (leaf 105564391079976) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13422362691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 116562057658446)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2629643)))))) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3121291))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3596427) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3842187) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20200947728) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23019520016) (leaf 24764350480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569656848) (leaf 26106527760)) (.fork (leaf 27448705040) (leaf 28925100048))) (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696))))) (.fork (.fork (.fork (leaf 31475236880) (leaf 33891155984)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3596435)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629667)))))) (.fork (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3121187) (leaf 3121315)))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3596451))))) (.fork (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4136995)))) (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 23690805288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 33891401774)))))) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22885597236)))) (.fork (.fork (leaf 23019814964) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 27448999988) (leaf 27851653172)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 30938660916) (leaf 31609749556)) (.fork (leaf 33891450932) (.fork (leaf 18322292800) (leaf 19932905536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22885695552)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 28522840128) (leaf 29328146496))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 33891549248) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2629827)))))) (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3121219)))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481667) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3579971) (leaf 3596483)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3842243) (.fork (leaf 4137027) (leaf 4137155))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776)))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 20738310220)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25570148428) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 28925591628) (.fork (leaf 30670422092) (leaf 33891647564))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30670438478) (leaf 30938873934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (leaf 20738375764))) (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 27449262164) (leaf 28523003988)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 33891713108)))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 46843117578)) (.fork (leaf 8176315) (.fork (leaf 8471527) (leaf 8766475)))) (.fork (.fork (leaf 9061423) (leaf 47380054034)) (.fork (leaf 76781609667) (.fork (leaf 9667705) (leaf 9962653))))) (.fork (.fork (.fork (leaf 10257601) (leaf 10552549)) (.fork (leaf 10847497) (.fork (leaf 48185458718) (leaf 91413127887)))) (.fork (.fork (leaf 11453779) (leaf 48453926946)) (.fork (leaf 96379790035) (.fork (leaf 48588161060) (leaf 12060061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98930238165) (leaf 12355009)) (.fork (leaf 12371395) (leaf 12649957))) (.fork (.fork (leaf 12666343) (leaf 48990863402)) (.fork (leaf 12961291) (.fork (leaf 106178880219) (leaf 13256239))))) (.fork (.fork (.fork (leaf 13551187) (leaf 49393565744)) (.fork (leaf 113561756385) (.fork (leaf 14157469) (leaf 14452417)))) (.fork (.fork (leaf 14747365) (leaf 15042313)) (.fork (leaf 50064736314) (.fork (leaf 125777060587) (leaf 15648595)))))) (.fork (.fork (.fork (.fork (leaf 15943543) (leaf 16238491)) (.fork (leaf 50601672770) (.fork (leaf 135576150771) (leaf 16844773)))) (.fork (.fork (leaf 50870140998) (leaf 17139721)) (.fork (leaf 140542812919) (.fork (leaf 51004375112) (leaf 142959026937))))) (.fork (.fork (.fork (leaf 143093261049) (leaf 17746003)) (.fork (leaf 17762389) (.fork (leaf 18040951) (leaf 18057337)))) (.fork (.fork (leaf 18335899) (leaf 18352285)) (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 51675545682))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18942181) (leaf 155174331139)) (.fork (leaf 19237129) (leaf 19532077))) (.fork (.fork (leaf 19827025) (leaf 52212482138)) (.fork (leaf 164973421323) (.fork (leaf 52346716252) (leaf 167523869453))))) (.fork (.fork (.fork (leaf 20744641) (leaf 21039589)) (.fork (leaf 21334537) (.fork (leaf 52883652708) (leaf 177322959637)))) (.fork (.fork (leaf 21940819) (leaf 53152120936)) (.fork (leaf 22235767) (.fork (leaf 182289621785) (leaf 53286355050)))))) (.fork (.fork (.fork (.fork (leaf 184705835803) (leaf 184840069915)) (.fork (leaf 53420589164) (.fork (leaf 187256283933) (leaf 187390518045)))) (.fork (.fork (leaf 53554823278) (leaf 23169769)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975045,43893531317140859200334999466348551,244597423605445758851319034609527066632,244597423575720689470342858365197520905,29858083935002714665165517558812685,2795589178279578608743152335584827031729545696354209435669,43567507215594198805125342282715159,42512821916204311943080085215842328,3763488851832612090560235606046,43567269502090665129625028923592737,145237708838,143085244455,24989711405599679413259709092335662,147387617327,42269670743487100654289191162679346,244597423605445758851427121000583958579,139865002039,149533528120,291121621541477460303176515835970392123,140938743868,3347527697054309484932488564797,146311647296,25963385923326578785330459764068420,285803329829589708031888176537700601926,42918648374063510722972253082226760,28337441763843861024842,212692057483963869696491774885640048720,212692057335377215059369014069516308562,3624840776063483376198047174739,265862476112590165051119559366939250773,265862232723678548598829126245079847001,43162096766047774152942870219264134,24990355211791360284353322327609480,43242750948432238402841872903016587,285803329997958015855437189731939979417,271179793743935201531046476141237637275,4199373111202938668743448072349,244597423575720690355786573903255998628,212692057454219458830693445273608261799,2559092895774950292349103764194101960577196,265862395022569459364472591800288678062,265862475835286759219624245176182509744,265862232723678548598829143839681810610,289791500535351403257753963260164870325,1039012196109621748745389116688509295094086188754477969228154141945158781285844254591488004279,37321971159045143031472553543995577,2221506200552036980309000792616955120718010,126832543292519972832913784789288390686460589385383443703540657986019731258738190753108156,40891863459700451058728490971697342,212692057335377215059369014069515817151,289791500822561956476607493682885169344,149533593793,311059148824479106845913790120268009666,34887794776707811614253449079099588,41657524977320113908159717963498964063937754140873,42594189297145527381072347183255755,34401314102605517420796239815282894,212692057454238801643915383324452229331,503904675803686288663511510773064148876311982314278486355753144397553538076884,44542568424457712653901311507501270,41945152189828673927506035142103255,2733473160643470340087429075160,30830530399281991810323858977591515,496667670226354026449538324210021154635482608272675951103287045397058967474400,4476666848432088471460024291553,2177945402285968896952347396363626518450402,382684832383370896579460635842093995342419967117436020876945986139269480485093,265862475865002157194043504385235357930,380176407275923842260080016913644009504578146004177131,2384862337841872064374718752991332957622512,434379264244,326455038201,355448426746,415049552126,473575624961,492905337090,532101697796,591164707080,591701643529,610494419210,611031355659,630361067788,649690779918,699087753488,42837340469862738669863241236418846,43162591934802553608735312398389536,43486615319706200879726026239840547,495763044529226985782241007476876614429250264466406338405101747659021682643240,499381547317893116889227600758398111549664951487207606031334797159268967944489,45110396607160740651623352146137387,45110475893359959425771834543509804,45434994447018386152554990564086061,6383830549860654,52284005576271794479,50950777357238407472,3419248493249596529510322482,42302810534544216372,49581595109050618166,3329777062053555943322685751,138791063864,138791194937,138791588154,138792243515,138793161020,41944676733798531495709248820711741,41944914447302065171209562179834174,5120248157181329974775091892543,139867361600,139863953729,139867099459,42269195287456958222492404841288004,42269433000960491897992718200410437,145239019846,145240330567,145237971273,145238757706,145238888779,489430664649021764235565137646978160394653234231073415850820946396564396872012,489430664649061256345014469234213994468524562180004120059193911033588933366093,493049167437687895342551730928499657515067921251874683477053995896811682173264,44218049870799285927118155486925137,2273827090665810,38375192269722751315,2577733410642181492685607252,3017836126260981110517076310,48248287725180031319,140938350936,140940448089,42593713841115384949275560861864282,142011306331,142012092764,142014452061,42918232394773811676058716882440542,42918707850803954107855503203832159,143087669600,143085048161,143084786019,143085179236,143086752101,143086817638,143087210855,143087276392,43242988661935772078342186262139241,43243483859711855619406721116672362,144159969643,144158789996,144159576429,144160100718,144160362863,147384471920,147385389425,147384996210,147386044787,147385913716,147386372471,148457951608,148458738041,148459786618,148459983227,500286173015020157556524917491542651755897295293477218729520094897306252775805,149531955582,149531693439,149533921664,149533659522,503904675803725780772960842360299982950183310263209190564126109034578074571139,150606156164,150605697413,150606614918,150605435271,150606221704,507523178592352419770498104054585645996726669335079753981986193897800823378315,1882665117438262891668211232750194475127687161476879539498943844748,37041964050689364366,43243404621879115461828206064210319,42513475589652959781402306807206288,42837994143311386508185462827782545,43162037289307330768059620097659282,42269611266746657269405941041074579,95713178291731974308605838146675282324,43487744333112172858460556668047765,42270799756893072633023721590886806,44217594224227918884573400583508375,44542112777886345611356556604084632,44866631331544772338139712624660889,45191149885203199064922868645237146,45515668438861625791706024665813403,130277650313516863535089566612413616540,43893095480028267547037878207058333,44542132587345121000604190248210846,45515688248320401180953658309939615,44461220852975272587126889360789920,44461240662433752828473741698601377,147559723946251545330891653935021363618,45435014256477161523720047385776547,45110495702818734796936891365200292,44218069680258061298283212308615589,44136959851301934857934275641282982,25187042864483209639,26520271082979660200,1782163117026353967805829545,29150615160069886378,30483922543940473259,34411540808761938348,34401264526974030852492955592593837,26286993318058866233089087030530478,37159692081219635016118158491750831,3453613976466315650904311630292214142162587431484155951037559033927543628053778864,3453613976466315650904311581252356834454143964017051082227665158127891718178509233,3453613976466113436493963466540912957308497692724673677498612211635173274546508210,30830976061325863755319075576123827,29858083932583091976360202806530484,2931520601028285667213412929973,2614616411533125862831633338806,2614616409171798506208734876087,2733434475017242671953838477752,30830500677841897104213320446415289,3763492480381300689683561189818,2674044787859293618926168248763,4952064842608042356492755145148,2931567749578026538715247284669,2931509719957967308410813944254,2753243933792595895187973280191,216680227991626146631373964474400739776,3684254645279851767947855532481,4714380351965818014969986159042,5051104882929962842485103202755,3565412399737351657696087249348,215350837706835706419815510222974325189,215350837716757361802056456785755214278,3704068939906147500674023887303,4199315081582879438439014732232,4199373110022220940639400628681,4199373111202938668743985861066,280485769175762097949789580204547707339,3090043417567351111140193866188,2733473164185317266431576445389,3149471793893482829642153791950,2931567749577900431328611144143,2931567749578026538715785073104,2931567749578026538715784155601,2931567748397308810611199840722,244597423456874818921487508091920880083,34400789156790314666822143133880788,4199373111055364716153771659733,24015403004544226530929624579445206,34401264525766285732600836907078103,126832543203591648298614491974444132349241530772052161660986049843517913533730930804855256,10397551318104857167704530050837796929468401166233147544025,4549711394572603867728902718383357571207631323,35374939035030261663501614721929693,354244615838900883189965544579389297119,34401274451047560024702330778980832,303082807254490927556011996220332708321,2341300877963929563555027906908830953804258,265862476172014914599450145013847560675,34401264525766285750615235419705828,1039013191181023743908844641653582418746930025309380401276406025863510158287632182109032321512,303081509170366728758077727072353260009,2003742094175692808218062955834783149036010,33330803134418014599420071231770361448923924679928540703917130640251885959524228960747,1481023850745019859579198114395175669469676,252563705030931376126233574522846286318,4009416004804880655723902069730972559933834878281318284796810510707730084653339120,147926982216576352917227587923397855775825185558358575133696936530677648092275747228709372979815289332,354247131342993247830427383323773178358,265862395022569459364706811967606886905,244597423605431251298761838672990474747,307072357441409075894304606987517104637,303082807244587407241764982834264805887]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16861137114250681188508585667220371047108471566161915415820757390471490040448372445947428590964913966923160004459615398928520525474720218793269848363142084803781303912978135376277153634060935996094764379964652050917406158547757001292043198133834707703319090266973271557969686137117204366972730917004016442119787988980785161707360681963318168956569683792789529507028595967149375272998603258102103754331340150477895716357294550710383460211327613731057325990598469621538206470816676154237066874815502753843005875602010988511285225270849004808267883526049744390805849628188627368021462140772355305078429768081100397845773033792417368716553588585123326145035352260606480898099498682758006604681627973238289267903789370372637929101542512375907545464219060001828131052247574985928531255583239184673866205421925303925788443788012482450982042253791876602913419234250855637858138391625457173590552205911048622815339920607152765170801273414202024381424710434830513159390776111995539181406763290526586523849063831697645096989653253723958112139787682241059154389635408972690255929031287999603249406059894351347635158818345345452926336938786441893976839713268511270941493583252442263741422024057058484579458917093880658867433159932646631019435087435252455866103900982450942382675573437262912112788594243475419089523787136957589201648393902238777477571100330637377972351463859044064451127403421902719663651492666265982630881988631767622594825971500029457123426644709878626636333191061189686828103277475623141349458315734595004365982838968589277093824671934256782281524218467958669747546574605178534382377307521860661784407818064467888472655525669000168088830374567641556710785628504086438582455102576381994913277217598960729330456763834252552160101689949871446625043549665960462585912721926024205906570797049122874946186326902988521379423552802564920492879681135562015598244104708994860833844623798589362928483982904090258154711394657124084158451479503737632325118530361744853606635842958188363028090913435442980398258454219770281327517001699678824560597262105464247618730657480119350669228089143267170600112974100352628874582711159708934293848703460212730176720179454926495409444250508222412306996631263067478813679378054024695897792966830571860359702948583799968236446516026047728489922743795037749058999356382932160122975312318727553213076100989893545917737917432240490802668270336536674943399015232673641000200166488472925819658649230041937209466822763441974167928433136791715586830388203071905716627208687213230019643083764980511915877952880781752852169774710615092083182814759477640634998665115491082544610196936623550394299403233014442158568817764270549575405096857577842689128169240054980554816611107087667726150836335921116326025494340982875187069062940676979506846636618219995905768782398596741369371630702800113462259746148299321680666948580864792672198396923660887071486482908467406110322095520458684377950267888384227687231937678661851213987919177244126110515236135075794433694141957465261233012087767365969828354508517982227358500043757120110554196169513050824088099995234009619369191219675226719402811776406825170750255062338172035086756087864917893744015827246240636701098430371245616131093845212665600819209087918553259297550440973669595254301712540455415542496333759103826716421637561665430624547336182398309169298535039853338557493576605717386572748778147977798337790262451071421143751127761615695496319431870561384665758410422746190304674372828589647057496863879113306822312499938675873686754524071232808106992969260918003054126883623361537492328667619091605526690237308385902611969101927984444441322816667705031256212162144252370626077313140676315264489031900550872427612199033200234821638828190482999627688641611807347800760641747251095172573400065923130754000331577408257201099783845827953653072040362188628649158274715430912466007551199022293659890914303990654892725705130891922082133468695111179773056138304332106927900927607905723109184057268124144072467212075389410146283937662488235926682807336823529617653841350775071662717396969496651259474228764982604535659003247023546832803191405240586109049495168592525419605403747009099997084673630543357380691895674309685550463836760375475485170984778029168623867668307588431550684810149270917493582382459615004726764310392222177785032796269573347331222147070)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [303081428020921273522829946884962128388,495763044556237943090594976029584906033784819384685255525199501810551391425030,30830530399283615249872336041447944,305740289611161949215212099532488086026,212692057483963869696599885472127685135,4068701554494386547780770414034467950308096274405339441394924299879334657362661904,4157629879028645385866072930521140263539407622628551394577227724397411940926132754,2931643918988356115240303333907,212692057483963869696491781488079016469,55660805509654696436816868863805648613869297501200990381335310990289408537,1287211731689061390534399006215223190654449637381280283,334986226650931676194563843172215820829,4157629879028551022759920640060654326657575709182874765009182492160999340526440992,5620408538847735341439116704470729969573630498,5620457541502819598447302273178389679642317347,2068999877609126981555367684919829447741988,334986145461851585159093107308522803750,2945653665003042088581688901435088437088807,200727544564406592507241439458740343337,28559851265248772599960081387229739,24015403003335005581424214561460783,334986226650931677965469251263178478129,174443973988401363246565036099699655027577094983116954663274222130,36997412994932088985341109347815988,32453885830526723783090145503744566,34401432944849288871359028661457465,356907696754679460478670475375390560826,281815159470450015765102546134716813883,369546073282943220349425811689477050942,334985658634516796935778865867843703359,303084186616800300898129499820508058176,372204042546194121397460360335843201602,233962301564917945138891016524679582279,32453905642403350847595833979310664,372203474559489802933572223882201469514,265862476172013705378482625205320028750,751327671079381300143742187551609514912241527158018639,244597423605431250855607527588131934802,34401264547527393225536329593557587,303082807254484882779267842521732223573,180786690887019922300633359198328099415,5268825141150053860269454463577,37484250253795169763518807280128603,212692057454238801643789262742871118432,957917872726526151593719225228766893514713917566521955,40891873363221060705815666282467940,34887794776707664004217072038154853,5797086282011421563807322980385777983700895193552650077653144172892780,2177944740024889011115678203638620816970349,305741587804222453913786439643521487470,341258444614200906683808091031364788934652587824747120,2931567749430452586125570871922,2482843722555726864727908406820889285628533,69726928163061935027996488860364985233431838145105957847017798843084001623617351070304502893168202358,45191318289781158529746954191278712,36997412993724048717548217946083964,212692057483891333261871203593506689662,3049099504547007381474554782094345973371520,334986226591506925170187436274468262529,2931567750906282192812317610626,24015403015424558925480083706876548,14274088631969260665719811098101734046914876041,334985658654310537019091836544430641803,334985658634503496390561780943600489100,88431287059663199562113333663126607758584455467661,1039012194652419958275389174525276353393158694848976596536173369166412541429499976488907608719,22150768283195457215260247317844626,496667670226354026449538345162839601248323285682041459657334191162871600550548,233962301535226727747097546739365712533,245260739499398512666779906751748641431,2814859607507293618933214021940750292456091,446096283949101959950209694,271182714529760371142984030935738749600,353583896776798888393265819896591225506,1030085803425866628615685378725,126832725647487266015606222975664214278569481562201594040530017828303790414335163495781030,52093929536524157817514,489446787209458209744677170952992008092209706320317889614045370388946196271787,496667670226354026449538324210021154635487260895229269568840350715921934226093,489430664649021764235565137646978160394657886853626734316374251715427363623599,19148843016445345784024781799428786,116933334073062274364467678859900350938675508712115,86177518260,28559851247114885305742838762869431,37484418596715551046588189586690745,64285172562832214991802025589744495113584210926846770586325691,125910553276,334986226591506924726925142144591860417,271182714559505990934601981783142306545,573444380992459056197505340765479907658578582269857199235149119430058409304011889578327914248514799473408,289791500535351403848500148974770361090,334986226591504507170451836862151267075,236968727547448260767086522290024252662352056466834517009813836552,289791500574969112473386972039515607817,289791500574969112473386983034631885578,34239015205649089571513020943799052,289791500535351403996074101564446774030,495763044529226985782363607125626605880890612294334747405350398705952141775632,7258713083013303670230472422430194903333420135508447859475,180791640716103037802978328794078909205,6875365682011389847606433145545590144281239818793201635101816269050648,362234832558000212017263669949102101274,285803329829580036330057194135986017052,507523178592363938704354605776506379826587843991231960481351361176847416464158,244597423575720690355480296143245972255,212692057483891333704665103561531364133,4199335634355046747838459712295,354244615769565360657607717522465985321,24016086405474498940258565040116523,9024291642030057201534229712897559006688680354625874268972,24015403015424706445376282910921517,289786957275600183955413390601866613550,244597423605445758851427173781705495344,291121621264178891503251327662302106423,244597423595539820685468820750049219385,307072357213619646037375237846517355324,212692057483891332376283350875260326718,34401432907372293315395946845311810,244597423605445758851427173776336655172,4152127990820226573958276153550868164364326363594021326639509989856070,24015016763624011405781651561878344,252563705030939839788697532302248219465,305741506674584039602324779197553578827,421583737361610797229530222320844340143328120607550180935994281998030971769676,957909103716947191414602269145377360262650145131467600,212692057474045842272445419133804221265,40891843652658051298895665718629204,180789044280397931634582743388680098646,334985658654325046490110490913550373719,334986226591504509679515244874985902937,37321971167507476194809173950993243,271182714549567412066571908728794911581,507523178592352419770498125007404092609567346744445262536033339663613456454495,303082807254493345260005092149665469280,11280538133259982205459231384879482356524236259778277806945,34401432944848993723449451261203298,265862476172014913714006429475520648036,1742373334908632020553660800057733929145189,6807806187138529163667366914565373120770193979262806386912796870087529,233962301564917944991317048532981879660,2703702151933648721566110946157,46935312961145503190057853086285979480300860841012682770198115653965484911,162184233775764140360870569237741704049,212692057483891332376283350872844178291,281815159173344404860799690075618579316,312388539099347892855931011531362997109,271180037271499730046202059476307809145,281815159004974888111431000675795243898,334985658654325046490164494525854913403,334986226591490000208712833665045631868,334985658654323837564344945868183180157,26449272401929003310474641363014526,571203542558140742131799221918952642259792309783576266234655804399653986106034010257998477627644269990783,15482488184032183630201964352349137249663272799322773640257086162538807804410514019200,41378651200961074599653096927499137,307070978079091239923713595659675702146,2901971892952276043554826052449351789286275,40891873363221060489669272447751045,1039012195381069006734261300395488402946129514560786017528640895968541941062255741175074296710,24014927624687332720740317417149320,27748455833809861944499745350947777,212692057335377215059369014069516080066,4199373110760162767775937893316,34401432944848993669397455345062854,246643448628519642595595207,271180036964461581656322212317681587144,29858083932583091976322824780813257,6794577987854716311479605154320693656927712817332704862765228151804877,4679299420636222197714672956785739651484985347631637614371162051915732014188652365387990358679866169643602936,87588128288391682860859815896511048622956386165696843072934908,1595459957349382108992000183049648198050710214917854205,281815159173343196230200044816904393727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1598811740166441633478599700258647357560063206182541962446088997659366930374429931428962424009725630917542453240694453359418590788544929247303945721273565332563337408251657197469325205618507762589331862275023994392276760845136173766815147504069457191994749106539303558837223850631802377157011684716478518835773955432368738425685160713900863268592078457403612118301837583552856046862539502561512860265648188925769781056563424627422090296182163350956953636820073687963578533900679112946932077461319839392494505150252330309446368315176871453405515406486072270483091851432456382455350381322731952325244173300728432536002820159327813043931771370235270545865973186615941464636797611725998811546155565244963776495164691730505954688026823623242088586281597982682215959579622585332802689841578083564634274738019951699543819988937502193392477057850084262773525568678036776322146012275905604141890694349819276296011561497541029997659911383848744033190874220216945398110016206681070248150236738904570537590898682798786352408536249984030228912852586965261924758876436262161615476113198532734063302407584692294591417555574461183854475685510122706627423725857352954499358339139871800533376376791281908674415996538437001232723068640795509092470273525914230928968530217326725415400774576011420652982943920489378429903513246042341920482967487205828024662616047179817667591373850388735611129285037043572166762521240263031660672282846746053130124057799059016729468700632091092574629853642004066895434608507212144239871579685200661748756167593771299515242399635681150604227484798957471626080487492025459106692817895902827685115861991074066890883731336820354272396452156563567562555749594788876383333132167041432821232420602432723245924039988201018462813587902038761622977977598810275451299176372392909990222050215320038058714602049822110880371242881534745908750859073061499076993374300966824577910166329399474112947299528642083309966358003890083313083092243647593412039118890621017878923301913056246541387799631825047400211621658529232232657307940486740089475732709653331634364617720706291437749640824486020046988329308858372504965455907358418799231370168874648109256357752398908517167122775216907781356366402804927245352660293587231647641851015981943032862311256320711718704251199128267893441813583355665073969703797721524089968296159876514724045868214096083337264603737907040613255496624083140133798806249264217610387350020158081564621880637864699845440175910083747284486718266139522710131558968020078221353027373297248190225499809182194367992411718145214025250916573304208244685372928678556541849661636119180495343400956793336644771392200942682514361709604115450693302117207093949460283461773979212626062503416402321967167855959145727059879872548124358003118142734088440541333771536650591383474022322460536080592384055314500465424716515338309099986057270835820588092152174564987845564080716954431576227887562688660041278619506931633088120158749971672214839715957024926884099146001298517744200736593786157709439156353668048708858645588004081808209734128168921702151295329390321269342208788131969463082919620536763105845265284128279075235814635962474694692619765321522904308699319103389386956908668420038495881364017303586922968732726854635412031202156458614734299069587971213673528310789209669446908068930246456725535893961000985769839429572238175772520821820893862788348137304420234238532365557976415432645471762474604733767779500765658326763726753770785060046279730832511336576774264609668631180787116462520904631292761137569829060177334802559663067528909178037135493552100644110917858489961657070850147514)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4061290860783427467527515682500989478805285223062723560113113590839491503632847873,30830530399281401352353118770598917,212692057454219458830693445273608033286,25963385919704523783019442320741384,34401432907372293261343950929171465,271182714549567412066698020513477563425,265862394705648344612942549387177366605,265862475835275876673440246468148991068,271180036974392908297564157524103140445,271179956003212031039557772898600752222,372204529363633854591404245344308794463,354244615838900884223001227105633670240,2341300879343272075559443289259857728181345,5620277838513471104152997434859958932336874594,1287211732179710479923571814735222447685150040179250275,334986226650931677965757481639330190436,334985658634503496242735626774791328869,421583737361586112853267024724232538733947472256429892272779810990619052381286,2814891514334511264904423498508034680886384,61070655648136663253847741866371195897325342192205946101693253932694279287,3049095516132774056459739129932759820211320,303084186616802718602122595749840819321,122688148602,33573636745946893395305629941450860333304962205378052404329516717594162242724210054269,4640294272155848627069381402042089898038306710010700660668121911406751960784817024837070753625487812832358546004611535998,271182714549567408672370972777689912448,54455112777958980424833,27422946905149826026989546490664067,421583737361610797229530228307155046650706473569843255741889530508730667799684,26286983396404664655827450216944773,26286993318060046896774012997833862,203386325559850936588295129537867519111,203381133114390030497484927101755823240,36672854840491326993900825301062793,4199373111055454801342875604106,29858083936209869489209903001539724,29858083932583092084409215837705357,25963385923326578659207678086091918,29858083932583092084461992395838607,32453915507237153225034192329905296,5308427139790646515001352918161,5387812481848380719962680136850,5437272044353652465894066197651,5546266388730122256313482351765,5506652307472990087516710376598,5427397541800995218319548552343,5229169955971864506967905408152,5189555874714732338171133432985,5427395123654208079483262866586,5397655544949697129464526443675,5556111869978225804651614344348,5516497788721093635854842369181,5159874335076400882013458011296,5358043881839388128300522247329,5556114288125048972284382123170,5476883707463961467058070394020,5397713584015876623325587444901,5278658539781617894542712935590,24015403015424558907461287150884008,22068687852418981315028874801878185,24502874092334789106400322591855787,212692057483891333704665096964461597868,212692057483963869696491796881779102894,34401432944849288853340232105465007,37484250253795169691344663130608817,18012661614532659342149860099495090,15903033485536726505748238111872179,265862476172011286936547585587996529844,41657524977319446616675792362226858838780171883701,126832543292531733187913717593417523607563317242306713444357041305990146258426923259958454,1269232338635846822229556890971410757991748189237449912,18057492946359418080716258291430402316183994039114457630628611093992401788669874621686067523654841,699390664117710310739257713004411360985409898170833490740271027387,41945072953197184699051416328705213,45110396607160740651623356712457406,43242849976383154589251181092115648,14274088631965609663631308454577677358383535297,6669938462343471475432667843990904493600036108279608349890,2253109510309643503888491789018205546340521904510157884403197816248734356411887970577551987909,114098214092,24989711405600417246976269611570384,388070205934956382462776534,18057492946359418080722590892274292576699433271674149027088866147710380903721785587099289370662106,45110475893359664259779680321901787,2510092900282757299046933153283075968046305,271180036964489387983281088936362644706,34401264581377316174745946485429479,3495972896744041673226151105768,4009416004804786292617750073488677650856050937602060479178868645921899052929553641,43893184654028370315877685861258474,417060608875710661833158795869425591224532617884484002537141064280475268715760,147928050210094312401038102604605948176845571150797901973287214989551432116175346827729445201068332273,1481023850745346749501718801246537436632309,303082807244580152652856726250561213694,4679299420636222197717160483660537106599560689556418651451146832949179577838751905439359939317915274325366015,4679299420636222197719149412392820572135651765848183242864167678722548947740968677766784947167403393455068417,758628828181273728256836603576476871640328551578556230495842505989,127616273219113694139964103746319029511,4009416004805042415403904973548787743577744162699029257332528063260657279630218504,571203542558132592493738346130258493102381268762950606354055798975536664767677763937505770490787323286794,291121134763639718960558638954847081742,4679299420636222197719149169522147432627847556217159758222746485549570960112284157296191279100464821948224783,32845135911362244899339497649188075458826101564612264281184606599215396703988117574928,4679299420636222197717160483727241492735983980283137661075784953981078995221771040968140276729932497117353233,4679299420636222197723129091153921841624509000144417086463252731924523160606589031302815267301267133140407570,4679299420636222197723128726747871838629626077224699076255053364922627798230403483732582464540832215215478035,4679299420636222197717160119410119814275359892157311122041351837497897255562591670724533113273361798348772628,4679299420636222197717160119447181425567030236855595959503765854119359556871206821859212309179353259952936213,566442171894024490608754945233536005343487229376183376994303840442565020323150529901076628261989312029021767406294294,4640294272155848627069381402090981745409752834800996289483435868197027804969704278938642767193854322983660702153266271511,4679299420636222197722133716106160746579914275778822955557901567694271030433377672934122442453070711466595608,4679299420636222230318687923349216420012288348314048099102199515555629822351148574419368514642558277405218073,571203542558132592493738346130258493102381267959285424795329827430685750177621223100901074991751404557594,571203542558132592493738346130258493129344508046153932819797399542883502483487476353980603914410466055451,4640294272155848627069381402090978761470334376081143357189946987271987202232799494852338124409992964026678626953013073180,4640294272155848627069381402090981745774003252093320490280834975726437599965155561260918927428569149809705255629242864925,571203542558132597469217247222474634508331473067701380698837849587992954866436347477210327443277858575646,571203542558132597469581497639766958709128872175230790493833300870315231026671062304036371996753835169055,4679299420636222197713181290685229992921982969239397908141541011740002787502998589573473365136314421441828128,4679299420636222205874255600169828790691805661328727894190026446324478830701012450390220711111987113939277089,4679299420636222205874255843040501930199609870959751378831447639497456818329696970860814379178925685446120738,4035079456979229426366313821228575157109137654496512652167352263818806536486749698815907427180910021241831706917683172643,492563410275784842085731667630441303358049030089906329610272370524341225010688125213986213337268912501059531112027428,4640294272155848627069381402062463242105320446885562250643103681471717042453832453752012961137607811613018541742675301669,492563410275784842085731692074873019364471371600066354015701882719008855174605916458823095761094992110906068439242022,4599946617810740680354914039637524675546024139876992789106214859624008136693614324127406206216267044479280735359676290343,492563410275784842085731667630441303335813330453552953957839754809391625205739873471162423774066823322039962935858472,4599946617810740680354914039645675306431861254833737972859218933132128303550203233211799121613457165080374149144494839081,4035079456979229426366314021477359774633749476147743572096628818750717320391179090569740437245488013272972737347737195818,2582563900555343344684860054629819063831236589685828580339149135473212745684135357895918976038742221767412875147465561387,492563410275784842085731692074873019364471371600066354015701760101405922899313853829070609491319224284593565015840044,22478475410929869877562195434022671743290996563387414919481841437793319469564515352565941899258162044702059682209699570226477,4640294272155848627069107995750383869586998703725200954941331752488750777573478408537014483499264916841006111045428811054,4640294272155848627069381402090981248086516425014354134101187721376187704513553481590925326729877429824163689619890738479,4660468099328402600426615083311598675362565127186793697822619421826600479717189111986342306046644045296597078005117982000,311421651565644003200113407811070508952850728869597557575209850490809574008029842835523067331874434266724582625563277352086115633,4640294272155848627069381402090981745713294849211266456814601790966563133555600795404404700348615383440065715032016655666,2595530238574312794398315562486148939275439415652855027713988935257579814360438113930312062038671643257872010059330613431668656149811,676029001627746635917905948096735005175005034623952248191641570648666104174910561291600246206300703594926590847456564,4599946617810740680354914039649743409959250979241946275162234547079731346364828719036062885547197666748359391125159646517,37682762693105587653456253808123625949486841844506091463065382645615253061785460519179041048075589852079760982812805621191990,37682762693105587653467455812810746908223394856045190329977003000156005778548476012090891276572613526222674861710850748683575,102285481272,34401264526974473574346326309705018,37404526903163830356009870354191677,1481004571746467187767210688394810408146239,13202983128245516506623520665225158532456879425,5538029581334500441439485526808453161907907324339583855347244950499306881103267710114488856822999245014376464507941786950,417060608875761671269011519755075557147259062286510893288362048750486050739530,350924061353539424318362089001740211532,24015403004543193477223899436586318,364890367446768142612498218911770252625,371650874001753928632502398449103950387969587323752291875920182499681523059675832884502695632479205198360200295856409418815083860,528259996122553125859839694090074859684572028957901408817184347488,271179956122074826550266030353585804641,960911027232220818239393647272359377425656651473589605,5120677323338031513768032310634,45367538330292227616272265435781767113772672307656936545609611995368315632726432228969010446305280532916080833012865546949997,37682762693105587653467455812777351736945558193947169356675910633621258229934704654939418120663287049739866928089327791609198,244597423605431251003613896115611932015,4565831178013690097371721864563,4599946617810740680354914039645672322128125674435424416477604225447373909812127271782233327549707676518837069651034346869,212692057483891333261871188200075466103,2528847396715896619477678859409589013990217298250248603015222479496668887093598897906239387900216737534277005712752634087786927986041,50910718856896465976399917546194291143233168698623724279822829415382128004,417060608754376089276490272396799865918346748824681049568081535012240162395548,68036078241487473874333,3416561413198733639065037831731772578328308787367837675054201083355659330391381428,107066489577455947733575308234805715739897082639289666769098190,1878266539414430053980271060583536504449892006907071261471341870619025998269444110365608744404,69296079657099501807330566194574508888228116694828470694564707023154903781584141652915776797563154663639951185384,4565803362683927362713016374762,229280583661772430345033289548361232135178289277897806483009076457345140001330220740220415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16223814590745885201237804649595431043985472225638557100074669934044687064069766994011645118975404983573512068857633502118346346928753142413911749639025260699513298195497964897364492453569615034389352153404623988599209317316567909687168669766864111596997268888140589856308740279505613207483802288531588080891384150059197369722963635830469738619562501827109408108607207647857057848501961385966897618339647570067157911733823526261164235501067695553255867398447379705184757887104205977056342511880365769922869089087079319140134086654158086663044870374926337665311015654552501614489257094825746029296441047026047926244125488319178012776099736415196071279242305305512355646603894574305477456795700705889230014577618460301586906862773338489310734874581780425841275347436348560629442001681514316666812321962017505175298593195159924045461457510050072518151020533498621806661749217930759249729922401458359437193751052123401370356031612233625706257550643091692807524101038194338184725599925392797621617424833887935350049403386060694876582466915291522655606371874404253606168048441307271830020405910014233988525814520696005290119726322905595753140694679272647223399173348741276206320127142942582421485026459090710490053345522749512494773312174424322404066054053569196602180155531915659064259909804264924651855858205482097437961984114643787043363230938309533036668580107332580936886356049682501196584001594107196858029029736882587767139633764775392821550535474631096537829512431292242919978866406069119289116243229792023784357622708943973909327693711912311092656513301317936212404790435161939523139441726142653332736283945950156009659736919278383943646181693720978837585317164667672670566897680176463530217744996039011947290752426533667652818726084905447411604326370963003689768114059426774208944641790341370548745682558228035113763530115612549245678548457151467439534232242945829904638405383288551389352607590255942770935445422358844486991246759744100599886415157887735512167960880998114207051446597848665350604547533001622592037293716587081330538765373665460569981401707185377442027522043549680292884299217112728107721349989756863881209938983175767528002219830208354569234658756712595214127064960900315945204241967877183833423397649969759480987514322733098659625487254089000578879157690662289916195915220589183035907439608156051261174992421505653426860551450724194492759339741935351941231489057573627083632317813257672450485552125266216217209461820170930088212730440305974630831507605495588911683821220695156656351765103888099978187871157205544909324233023103353337379023911211925846237927439706573587501243713005262373615126229966381734048628892223247785936837309783678782859006654168482845309914498984660062920689176794217900533478199430427576168780578621723160854298888514553666921039462016007829798718851860093721500059705800469156751664975336098777615353989673525340251371017619755182248257002599554416455488818395913182167800623551706180996842874858039241521596566942504495799085557737386300866657320121020193164491859624690448851591070593209562152030677236641268085046214471927930638280712399147064738257155065399921812888158490397717157878584473717753707513586073732277982248232985141549556618754745487781728565615216839038238683393885981108066326351294253658187646124483634996242391257568658415907984604549575063982199500205019337907170647319585721327772240707350533700621832594955711768192062385937271670890514923754198334878522610324344437477081923743899719688125028149255338652890379111763169189084111319814214924695994602883227275280536913963548931308945116266668896778375436946688984226)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986145461866095072833575474259826329,212692057454238801643807279340403562261,69296079661579811777848960147094113591076466015983664039305520221892519068716184550334650515828288483100125665088,334986145461851585602031137876040488786,334986145461851585159093107324897466195,1508689152070141671132131361282143134982621822998943667,204326359652677446275835083036899110989939148536059278202539718703520533525728721387689363090857000232865511172976041604052856340327260329924,4599946617810740680354914039637521193736926940140918103797195705033091946007238715491691364716660268283556558514088417221,69296079661579811777848960147094113591076466015983666851594223234455771619586138001414397030278296097696012933095,10074078513481532987914087335203902102144668797776018736056614462138171257609948796446482086019187486637529087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1214990311410749270314473710809678310169892924149461940186834539023923218443036823639320162369061850241287885050627076484673014743218321756922618077818505709536485610552810568076985949261651288503558348333821523867475129250263227142769762102558341361680284367438752222421844387695971296131781675142385703413319854516596591211293873901362705059340181280361158360500901406329604270055986831052932381225755667757364681223906095135400566997420420020310906458773185172661900552699420256682249888521662171293636887419815903549909176601948196362581958807280277754149120917116564021333425406835886781178254857649899284300681075570988379970739670792536697179802136907467458048345536124007447208555040902625958851178367562282671811118158491780274486953717677170279544804022254913947038980481788641192008154921156408487805277258210618165534196116978916216817250025426784264382625974795052572792993180721881001672511238034427315530145513801660890061723842185659465160865412353254575137629970774019872982192208750002218804114888200271221234618452438010378907309916987751535994693494940515537531345068924385118596353673479922331829671236575895515015403361445840505285180180512411863722363147568478609106857477354903302575406572178180506854397268310823031752402726837073335805457401257310058694065294520323705509170564176191868252970893712529090441680482995516798161549173702417501342775369126596061933276541077381588709967659639351960840747729696646313302592976285531229342821960333869165697852208219775839421396994537106575025586738295845250683277248996776053090982503233761741305545373535215309289530667937916422264342758201078227156685020186830578201305091110464190560077435286469033101481381624055859563589118968051368194323250748993385564629386735505165323750770012396729368283338507689703616976549579421112229402606490424969622837552156571582923036921442219508746961714179499082231884493845272852345819775884385430231068985329594668130991719805974456802559119919261518079947388391792215937822066386390470379716791104343319051116076819066110248506426436242123635487443866190927914517180941422482182046122032336740624740142506964932315236781379431470543086730838203036788052167060525386882400034104487372623436324834130636429350813115143852824528716427283040214740446074721646233333247362831008393085536440620436502324390333558751396899020236172701063314460157244744373924560215209552816969408894974264169072101132036130711267494307969977246515938505301700321185680975220555559534425876012230121138100617819352738167420778536538682826892343736008821681910072140446168254197492098309330479391707053976940071393672910715894186038891629880367089554164052129562351143416590581278543944835272078956337357014881425607438765975581288267603753221165830427797238434556105051737464547622554433012260351859260597613963969797557456)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5538029581334500441439485927342693521168906233413081947493664790653600039228140335089153965562186556661065224098624411675,43244315818292581986897891318306845,37682762693105587653467455812810722460309869745012419033943433066655603385159740022597339373504610524192589910010024207423518,33103358707245695955364507380619303,315971628572131556474181719606844038374655247240072655257643096111,2572472061417513197083711146365639723119650805679489332489693167235530378087777500744157078974974315362590396678855039024,21073691127132268275648382390164365251912918374969455240753293260994077586963082232479920095661788974954887076206079700473905,21073691127132268275648382390564887265579805029251557032008345195020017302525678618079998030813847426114354339375859292543026,21073691127132268275648382390564862821148089015418521810660084282482084684904954626844990397128455173538757179335385091774515,21073691127132268275648382390331263686509894907448321385828343921366271535995656626151126659601076004966053761292298067482677,21073691127132268257300393462644315178163793467342514569345030011288797553729985561755439913951072707378960381632720930969654,21073691127132268275648382390564883191507852360279384495116968376263695199588891286207496758532948717351754812702446925748279,2539938075492379878915992589538121435021096153907736224269208490202660311813918039039480000272321588052949357840331980614489021192248,20534608192822723384120119725003574735962516727983950025127427679776995734728311098711714264710250728949806438389605570521641289590609981,2572472061417513197083711146365639722876750492480118321496999791515335588240307481729441698651709597227264552694603421760,1666142772828292549905123092986169907058753,2373971310124390039708249346681830655825987,21073691127132268110509761437787878451003524468408216887335159776969776708849267577042223890269607525355855187659159219836996,151208926297268830287596855945282380224875325297137720627925870899166361614974410712564714966602913861,21073691127132268275648382390164365254399534557018388451530204500322110998738746495367441852065591582213756941708802847250503,2373971310124390039708249346692825772103752,21073691127132268275648382390164340805491362965752637166370088176744979424918456227212327542306815212068893875854979664812107,2107401603209532760821308891497283840891570762531036042733231384908131392287874562810762589886992076944914817887490883149682102605900,21073691127132268275648382390130966008055098745715214952211188924954312166756633527681905017184593028853571367260870882203727,4599946617810740680353546607436965560599414467131832213579599493901761836592303055080381078461591957497665897785270048848,19960139378827648578792758921861203,281815159173344406336611280158658566232,18824324472458768444223765541558367,34401264525765547826800286557706336,303082807224773112025065313769204488293,496667670226365545383394825931941888465343782928828157602652212676105560561767,44461240662437147047417496931342443,334985658654310536576153805993287620718,303081509101040876746742897576557942896,2204283806928639874387787261303109203591206028061236383025019716474789210147598930831446808690,4599946617810740680354914039649746394080794646607961307854422981744956917945604922549772056014011492180463917108463507577,307070978049389141609337979003818416250,289791500822561956476607513468725762171,4599946617810740680354914039637524178222787730090350755051954639919002994312896919244807026319888460575573274041438541948,45367538330292227616272265435681634568843943765106480941884787902793105621531618959029170110692562535430870099253088760207496,5620457525548188950950143414262557164762896521,3111244093995536193421037920006558460694077258019810261642213943700759664681193109256235516141632423595323401978691176831281732360330,371650874001753928632502432047188994225480396353894826318915823330298793153581841509702063151032094509293449100194028077726144652,89161413381229870248192686123753782104982552189070,47371563053654512605329,8564183123648343100576448003193635885614733461,84176445466034819109764858844772842501464254091180716086051904291612394484783279073439378678668280133816957376663,2341300877963998888197227455792690379528344,2941454345225658593522458630298,135575279785,334986226650931677965469249056102160554,312389269266093624316066273632409295019,1335374072544074467467974989796587509091684458524487939382039145947531217141637478432100981207276173549290916982817665264527076839098754927794365,33103031854804450847416890883315904,3044700021336636636791155979587124452078629669685835761811214400364516235941196760858562105327456202748302278228510725661876809734337,1104537906381506617713100182263364248012994331827312843,18418567331989838239479334831397070,25802961177046738012380910695812476148277603605760044996753604499387678929559106263253,15253321440568251042920782840841671067903307951961962072819911969325898919570190290471990662174935,4157629879028551022759920640075620834397681166854699234606863519337724594531768536,33103031852386599208192030580414682,34401264525765105032823350836500699,413442106087033010988846678735026720865944806794246795699926906891371405547746,2351396536292164468463608112800688386764258933008477359089769589890587913759722548653547241179544743962727701066350970813704420038899,388071239078751689385285877,4199393665450719392253900003575,354249403002612062446896464730129766649,44866799730080611750315052947904764,15482488184032183630201964352349137249663272799328091282406971557490558294752681695486,1306811905006323076987107808373175211170047,2703769857682865580741826779393,426754503997075399563647234,4599946617810740680354914039645672322128125674435424537805592152563208867887560664247351588117305985774626620866172131588,3111309755362804191233874615850274739775921333800159737767163049296296680859625029589593640535526979635136743518599198351415377500423,16713943590071195630857140886214920,29858084063148851544300816377092382,45110396656728470197317215730112803,138253748573827632040485981406441773348,2416733410593332912086616512805,552514816676287322310940966,25963385919706884966285067473131815,25963385923326578767318260009834792,5358054767337447548324912797994,561516921119475180707386967730184245317659287656981431463724512802993761341770354123411956491034529414189619670522155,82372764762464515190737586120724196527596139034755044650967927979006655227423582811991584526079582527165630093612,40891804031323239267053499924093229,275037782020220154283263157839136419231020740296650132373031496097789392567422595373734190,1219691643706588112381437673259745670076722,314022468434755028940615632501771340380180483236393133109046874388048705964321385211655557007692815243901388959357237,172635677713470004940854173751437138095495677405307103453011035616705698749447418610504264044817689502549916806903457941651822902,18057492946359418080746111933423186380342638434153578225842604985547524471170515874040920417933626,371650874001753928632594196633122323434594523983416205032997997681596753540750280280310701146985449827319552735056602558619556155,9024291642030057201534229712897559006688662335829318277437,3016268536164266604342101360234427708220789828257075796286,777481973821236555176952974677907666449229027459229721282288289520203177430964538455400699353952544546078440551801711989016564505414360411248959,4679294939232693221370652563474451361056477672429695846188532651898946209545681267299796330595870015474800962,673062591200571014064778206083493752905686124320696212926693284164,16458891953820091007365321505732923084446472517,2009142086154061569830041111404025210837318,37765394689204368728325238026273064621434351444282245335075105998562683421014515101198924502015363304067155605062140416858439,3475846057599529849852167853378810806297311470691174127790613619775196608188553545,35121170814043374332528783994183767277032232047502945679153070543907443378339419644155750748941081813272713758011925106628938,37765394689204368728325242674247612532827640792285430237503632692827886900741696870779538436480941356199909997705179112249675,528259996122553125861043972448402215669221564191593622248404130124,13512317974326394475183901181773201024405233886821630573774681070186613341323860571824149442514188469443825506545836636274642453796691819814199597389,921591829993047712885147511673375922489412435538744578950473455950,314022468434755030308014507159774396235696399938528204590807901814518051549338658468681253619841489867761498357602651,2351396536292164468463608112800688386730863765212449794191484691274804568790046542404909235614851642063947949983856951521081116694877,2572472061417513197083711146361562666984663057968342285628171855116807118444202245469264012219434039958645500734051817823,285804709508811731431063030512051755360,21294430418506025786934206514259845263562551551954648928950625,37078542593447568322761323724806502,282480259840127418054408643319870986602,2297891165050778758643886168427,227292201527480051561009628189231024204243838071256308173935509632740350255985125863364975,269076641816022623458361600669370678594587276250410098630609100667416449642920136091113841,413442106087069212491062998554521912010866130407122540986253767162750592358774,370205900027974678770231356408006351223,30830500677841897104213321788594552,36997412993723163165631924589042041,172635677713467541714258339175258939875060498119564926206745224211509183549916355324365220664783004727593258414071802396846168442,21073691127132268257300393462410691596109943927080559070232735248754126746597226665042482238095517424871702821473959452711291,4599946617810740680354914039637524675546024139876992789106214859624008136693614324127406206216267044479280735359676291452,2572472061417513208283254842652871853962824908295429133130799398744555324341831215926646259888392061568932847112561990014,21073691127132268202256422303746962985103069106160386303285184096732948061844102048839263672678178409649011245943238439311744,21073691127132268275648382390531512473614096409721787881558650672844379285468873577320400397536728988723786297919617640798595,233962301564917944991317063940373485957,15578673360393458889242213577300359,224648781046993419442196457792586488200,44866631352100200764527135483402633,172635677713470004940909217718220666167817446977615994380460219268007222346927331996938897877307571784646022835651827942864034187,212692057483963869696599885471322249612,372204042496676520563914927684375878029,33103031856013376667005104130005391,41657524960963959850114272443703956408225908234640,311059148824475478297567515156626938257,37682762693105587653467455812810746908223394900517495332835584205549606960876403424158075205760670403949597242642347088517522,4599946617810740680354914039637524675546068612181995647687420253225190464621026391311335394273144771401661666856016124307,11196291815866810011968004041531986138970036628,237084371887750154247061116714514507442922106971863562658211980644824010896799375208970595175151892207777757284263045384742337743120365675246351270433952835940467409430041870834076,30830500677841897104197928625805735,212692057454238801643879352328409586088,233962301535226727747097546726480320937,6794624082068899688024753666735433501049681592151480514940812948937130,37682762693105587653467455812810698013391537549130451595737138012316780782734531879110646745815876595937878066372751105563052,25963385885849878413316749631429038,172635677713467541714111548543507723398436212055665068931252775334281699891458399196227612818555827977224131565919769336953805231,25963385885849878413301353515620786,2177945404801116462586411520497713007827380,271179793743935201531046476143653558709,2373975297808347677849115158994580443404727,281816538674303064078691374547804264888,3763492480381030438511077398971,233962301564917944548541147577282632124,212692057483930019773542571871187147198,3050580465614672569824460446146,1017796326450663813898155357799849828476367701811501509,33103358709663842742498945082857926,334985658654310536871517881755730975175,212692057929625917110103585463821408714,34400779250852296318503275804760523,112543654968936352920353586962009383450412436822477,311059554472667551330975994101652658638,212692057335377215059296949878408124879,169708076022961152874557034714020101855384631881063369698823189531240840781754055492847453162104378203276388133236972335477455640176124598737,6794577987854716311479605154320693656927712817333442678467390161557971,289791906777793382988576456890967005652,289791501060241607873256039778228804054,40891804034950016671849786357062104,265862394982954168886102676221156923865,334985658624599976076242709947388533210,332934946894930164532674389519950816254400453669990413931778572437278433581536,34401432941222658986463332766325217,334985658634516796935760783291291802082,271466519819654172964233527870139806806520137470813457687970903460170007067304823197811625926425718978097409370240262560892951011,22581427135289880746469,5405888960446475188039995003887904959727092910181580633823164801391079,2814902813746090523622507485805807757531627,488765274418021663360330470658636408549868359945721785088722704885,660061923080087738287069035109938888723430021800868020820960282243415988138369706470792170601320092119363080408898047]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74938705707799323854464202775519343614026438499743515684566625869939009091444205447824311298028767433931444374227258355623079737693494215250346016931299436608032195376949136999840767678725889495173829324032166068316029289242499177071941628781059454463201371910788623244427268843365035908520826113507499196990665747282824165813783946991438876393862223100132666660489930902136510385741102798739122675086694409443755980944285913364698930169936246202087188134791859748163052696289373241716432923997140502480656724853378036648527367094575376270144018075614659944203719763330714134161172757072954840674026517617824634500026909576172108285323936897984900307837902974482452156123627023419177779273740211171269290102961660207473367015856774856470304828572851037644204221849595712608569671010041372853064708808091101529937937938839029188221029289949153257684470705137483963220454698666534313087872008285233687476253655935642187985337434146716641542251541627975234916434263616391087668716275008216179580101687097480855243168763844557066009293827184951521955869872934205309975480617435535252157485182945181913127220428222727039796011995211862084458067063541531358265811923847248788939774222388843139515953812931346399969216968931694912068136563473552656740225441185628699243682165368168473891689580209509962762847311146183260574684490081596692276091633547915485082573887297651668027203396436136824010368767277580484585691208790134663857133321436565298811141676605817696481036019242550198263008921584396631712903391748398900839775420511197870110484423487055456482565176603681000751665143828129887875128226669820946961321927417119203495728916580841263491354185182213414223799767615748406944679473479759937324125119662840888296184282478965650682472628047195691976084489658726840299409505893294743465485825384678989726223993714186549696777251296822545459791450213423355601768818943289205638886713930594398876118269978478452034870138783850869352369918448195084652094179536093867276309395387183105899893741010236146517995034334272627451585158405143993193781139299740681087336541236776389070850672932689875042849359664008332353580015947241749221294047245068562181907903110478564764687211546497209089298673723679015960504559671448565395507232075626643468340478945012753045965054922763295513145068360705974426489792826834852282890129251682165511892115453988360968587738641583133182040921781755658509669028779236762576836947618377183962073480897925697112079725926728794940257443474681757601175710961387004037404470676631953036482691276342679777088903000455508407123052543295239610500736896936707796653035139781258126827266167236135066867443573243109528127045721416285155742991438981697075167215851200143107816235566950797019405354928388926470799000629633793292689574067769874234534866673226165473174224572146952317669521533627435627610730302359242179555039141263596234533157769496776110762564016141397416586291163237737823686682272416940105182506732791490494152842942641211649784259197499777242940270914212696437463268982789535035468073006741173560821033417544801952463626433947817105519682747537850606824205897997183097419065234986045516585695841174787427506240578323432794797730168285819408635556977976098915560608962449698593541148381790513694637624625276942008051881394095453147797525409647974616542387642027222871239308697909256211882370222007218964570755302688065204711446953459891506676554592918574361051540208166909637701453250970911818029779007922188517100110713748484980831439986265003456687427224852335764536365709019924774532780806944725098275705613632727231852657375186779345087321753875188717050502103402015607238972023134983398565629262650700452136908205685291772821703337006705835771976962419883650567602939668907753887237146867152730836709790626717987150877876920193904149061)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1328608593064991692509823165238138918017559,30830530399281401442425111318010407,44285042363977524740450579296995331952174747525523452212100586812762135412,41945241321511058780127383565474678,21073691127132268110509759797149557553163053614329540402064667979282175399336259053313378378225985523131851554403397725690745,252563705030939839641123597313348868986,11413890181929088823390202195456642999902275305499021629760498182972557280997514523680969145489088284177212202351256219795399484380941107618667142021,30830530399283615249898735058951132,5449923915134968044179806128319486346648108152177971029829320579185846330702301553679158426238820096311139303,1629755613610985151365962360159569671136888555182923159765843772710349456857318988784312261611,45698066314687351915748223089798152633686874649139077155251936393005518528344587901881605051525138175339876439025377226103788,211377857962345165786625230624541271646980614443488457904221621302252749613087060692311023,421583737361610797229603782106805902808529321264853395776807981475895784676336,180786690887019920381739585985157635057,37484250245332836636206585845586931,5516518345920857878089835912183,84776730046938696971980846140639459486599932550140,38332820853851932243666378646130772316589572734870608486087256320103062024740828484095588005377811957113057025021,271180036964453118732646767208907840511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 73994698316964593854802632718224416835488026842119535332305919687228289069421713355320972499853172489275549960994570872487775370657663184262716456832199917919100895085859560209466808609673716267555472749500724334052973993671256416501869099948098933471566582180385746826091299722503209815693433862521419753501757993342216033769332826646912322577156451247083946204700952421654260266298192352377049080085922570838261200536471923529531052444701732412385558593830256041650817011614186390022435696832077482302116366518119404160242700491136094863418098201239784489612458166228385282707838649694481128265433823268459694165152501942972628751923455218428956189569060069558022962815445588096147596706388786582414704162998198046812657375810654816070297573982678594561621234846935611192219646336043690723565314086964153411074599307869538430980756004003311567336977050353744103354686574020963976734861645973432447761428486041585537613733773700644265905306918068627902603621626204463784580107211332002682617879466277135508701914262685161938333613472833658911248713687963606916372390518325426608116500758727575606602909937957100654084250011568364792399202216365335658688401011152285989316933456252100775437036248871648800982821063622524589362459903190907616859427696739519426668492991778907958323741287814759260741415018154806126364137448018363640513667556131497383415250319585650829562934471037350369621104208241685894917668106660668297944107759298486038111625685356750479915293835781736134904296255016343201336016739262947367479270999026123624987573218127908515772872073456381904731655885430585077776693441468633676322811365577630618067212730195034462590584802242147984463738618576727066100669029202963222609205872934342378098830587814069798340015545200621299627014694485175383068368129985940995905670628956609081869682275122815340250777797546831970008724844612741253585288529658755542797177130439608326442479270441676014026897155870478144488415514505345149763088126139559267717547252666659014537978422117054687249658631228791214261514981196517345818642614424893013807187995207907067520127960106772777309599049367567262143540731848327654323425396493103757691712427248610375327024724499117480617214300324406088489932923374714849249151771031464810621204456802992413541856048007980898572275666149160998029910233431159355846911025826424663665390324527180202048542181535420850103112820249389671509940197322879270426532303654333861142832833596937508575310120466376882230561927914648045065378590228562998273425690022801806974534684069792574466978057396367179990176328483863776835058794828998399695692159025287767645958741752709013039216491680466691363218449447163459844734445182605542669372848575465114420993148497035643514548665649463158436373747925636372783129025376478835138882456460291394658051518187266174705828258505074275263481501120899737815727163793027976107723104807002106758988)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [289791906470745565996116862691509181442,172635677713467540361295905217046902942558849034012739003096349454734933301720670300134318615491531025555956757071392628759698436,172635677713467540361295905217046902942558849034012739003096349454735937687095060159406107648262282164097047384386592536210283525,172635677713467540361295905217046902942558849034012739003096349454735937687095060159406107642945126752424431742825209683945561095,21073691127132268110509754054815295769355328251222258179088909845548697912807699011246871047299247757587522441033527291124744,14538188717383966537077115893815628735301732655837647838009951239623856200927603955370712701464844741583161879997556133845985063187094538,1774681239915034977670546373756790617102262287089556620850824125930646508902123750241253608737076097708015460990619719263082936114187,172635677713467540361295905217046902942558849034012739003096349454735937687095060159406107654244376072409947833629846134142901260,21073691127132268110509754054815295769355328251222258179088909845548820518444221210865003375762233129067534206814504859311117,172635677713467540361295905217046902942558849034012739003096349454735937687095060159406107654244457182236485665907290619512986638,172635677713467540361295905217046902942558849034012739003096349454734933301720670300134367619475599929051521084901079623424646159,172635677713467540361295905217046902942558849034012739003096349454734933301720670300134318614826917027661079640778657735894998032,172635677713467540361295905217046902942558849034012739003096349454735937687095060159406107648262282164097045760874935871466478609,1624989416567530773933939020555647820579328050362271084305232492004099632740670127533698199817478411045316534342245097282678330391313562948705298,1121979619323294228771691100008418623159565774224060377828914416181323776387326950200899887204988800655551125786465378439165348235911560867978259,212692057483963869696599878874252483604,2341300879343272075559443289185064362351637,281816538377196244543788873229991844926,38178554669698274102694830762388524553811105314898020953428049466980994591667075081751342260906236515255568540303371307949130,334986226650931677965757479436548840526,1305154585060237022967179129531308917505660347863670211,25963385919706884966282868449877445,25963385905197413947661485484056014,38332820853851932243760082301042158668415737795356142625217560540709682048769579549462254868120048375393553587680,279024077878664470932851770141644714172631949518309557386100407610813526280390356078337509,334985658624599975928146333195814313446,212692057335377215059368989879186529767,289791906470754029510015992413751483880,4599946617810740680354914039637524675546068612181995647687420253225190464621026391311335394273144771401661666856016125419,40891873363220765035453339414568428,281815159173343195934980046854309715437,34400779250852296318503267751665134,4035079456979229426366313821228575157109137654496512652167353469022339730729456355287476683052861912894077044012309650928,1889952170902366165796138226605119293037970868829927542159733637627780477346029041,659898554742001365727538452623034948865824237395627574019904413170,5405888960446475188043283605590250482443196574274494676956449416322547,33055370911573847460792849112384354867306402432796149363328390350050371942916649969091485164207051935231470800643428525907444,184143670566337494036989576669806467477095254864926553463890406339137823986079169553601704460121288518013281587550926302854880757,33055370911573847460792849112384354867306402499496916113512509445364690302687516474911389465480994862060576514183955277258230,184143670566337494036989576669806467477095254864926553463890406339137823986079169553601704460121288518024162657959359295682354679,4035079456979229426366314588910031746810334439197757916525083666523804254423315954485968724419386187648045921232822050296,4035079456979229426366314588885587315094305781156611403125025804518512240125622380505610816233668935247083367630742068729,203386568948766180408340216904882953722,29858083935002714665163317998558715,1508504949279436751151018612079054581572364327853478325976190208730217054093960556983105162937313595783082469819080248621788079169020,270789598507612958398815019928652635072975541488421577690037171756146784841503644781282158010252519927023169200959852489530777085,2218308390974365355203092643255522386517815635873149564436784731936165680781979523613570563462858038115673810608522928890963325722110,1508504949279436751151018612079054581572364327853478325976190208730217054093960556983105162937313595783082463773122912917741079993855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 583628723415643172921275503504847565857701249186869403293052414114871582058769458887197254309757120646231833210499345640535621307990170017990330446262325716658896591072657283506092633047086914586807136156556882718446835406166209749165549968227966895952494852460569374970476427649207910545370268920233388498213370855559977298099386207316065062656545081566338541816968083807207922658655590750564556490438724449694302156915577951916879456855505645852617021631178214294050042441486462371211518239833649082367056772835183532643132711658996372135480643319346220152403082111513388676014315662947831206180532240813883237207304881942024324877920505061618129132759251977178338574166553536495762467005670582953196969433392552811778301552262096322653091424094953007050985584547562306151858406149094506001856379228603676795549454263058071076644430656173689917959126897811758182853585153711570873574301798834308338330730929383798941480105314859348453008093829271474376959268072717800979056538444406809554547217285164887636565807290004667488892198413843258517427727954515632864786450078904583983404665306514967170211213251962796492112720829403884777704239914909711218638174109884535357476413784204215240554618538895434004728794830142709374602757919169687884584557102381478753533136073555880187933639626847897265524731372458592475620500155953676445879949926058279465975308585403712784230629025822501927691565782773490239292046604632661701211409166478860745147571128162831668368817078100832233560544683007052778208702420961011388923245471471951494636830550597657131854001194372246006940875100484520945969537635845812409245046315071260695241481510721542124600453437670083010205764294329700242066481967329258481452339437956685518681783612880389968125635164432101237658304699023902190307136674343068752937144793699448551032318926995437817852168650267993223700713909338177608110142472643980673178798681873038086252522004244902296621953432071475856757592323225975007931128522558560983824099811609650783447598563354276448731196711489976190153493149754887742397184284343694141082776242674570474657359340324475219795881923193604652163021226236634458677777266202681817883542554650021352610393992613509946583776774731799618637147846159038236462302609822552992508210965096228274189749976763702959488121491075762042404259398511859995948333469181452595478095237854915903065176347081369545594364243361876528491752320590099244884864869830097501777727282514958500877544119458119564056267481486679500921214552295236736343724400999747163876728387737538249489401735068848599361342778763756223774813951875875333773522904236011010447839105840228541987773087356215395703008636718832417823814571612969742458435872470428929557426566846001445595998247013963009414100995598124485651344799311474940392047485286590538398233402405356027948534142526452347031628897845727670436826087024353952520851589803520937455457786804152401512024116055485125574083373226205842421211816287397038581232256830236259875611364290759527413282977613165795950306215915255980910418)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1508504949279436751151018612079054581572364327853478325976190208730217054093960556983105162937313595783082469819080248626187199421952,33055370911573847460792849112384354867306402499496916113512520963896591551129811559695667366934529741211635949242998717521409,2218308390974365355203092643255526487913326300445990145132787271934654879313646315095463282400199123315834650719830776816555738111490,2218308390974365355203092643255526487913326299451100838701685771490023804777094373825178524981439613644245237646428786175974987374083,33055370911573847460792849112350980069870138279459493899353621712105924292967988860165244841812307557996313440648889934913028,33055370911573847460792849112150731285252735114086381621253564347331628326294486179184256674161056279275470383067283020946949,4035079456979229426366314588885587315094328016856247756500678237134227189725427328757353640023232137336262387198918237702,22478475410929869877562204183325984799450104353628729670885059367570535154554333720537510419200146541763679707583112168971783,27745630069272467231568557726637566769615591534923762115291767241150964287752145116681,28559851265248772581945684221500938,270789598507612958398815019928653135731607214288464457849326876394362470078825184018648393582648613186025237928361093923258605067,1366734840804053956537292051786639048023564,289791906470745566143690815281185594893,270789598507612958398815019928652635072975541488421577690037198722675470221428263616917121760112595584098535204066653046535462415,1508504949279436751151018612079054581572364327853478325976190208730217054093960556983105162937313595783082469819080248621787810733584,314022468434755028940882630881261454140479860949664327120559923750330724308013896789951733453573628484661423324110353,2356941875680406098182013352462680673085148153219891667460209750520749933653703691359050780379098920497599849986902064027833649438226,33055370911573847460792849112150731285252735114086381621253574220358972253530739108999352018264086175690664184546463112601107,40891804031323239249034695851908628,289791419692917496797961727574533381653,4610033531397017667031889974883740769068264059561074510295200943746650713150843494831302709896357796121680553485254368791,35537247895951966520913191889477144,126832543381478150236115881395933642937759219534071432963310361833777622508436233731350041,18172382338862000989829891948231205585631734258156564256055113401669136024054784328741169492763906037665527583524050223182711615607905818,198362965889591158927482790595171853098062506147738169470853575684094193449788833927453393532407032581969028696969500195568225656061485489694,20716317873896625106757450526613781964495025195365250205242780321903962791853351650137547796729033250989306934998404098771220120821931551,829421885018176231448334187833250445959690543246081858101511462433,720756427879226169323079514130029983964519329346423787116087457784441180063746554955523193676670364169711029815528142954663745427843415282350423169371840034,52175932043620179419766285867231354369140198090413527801223587676284015402293524548931908845992145230532640184020858171579122546369262610167347898588707,5516497791230301218431796682276,50469007090706690928846167253162334229498790548789865720005519271197941285,7871687354483501998499691075807841635354505588774858235431,15688053439406670658686379368186552110914495665629604891325024380906095265821018466658416634273324,363527818257259353848581314657579216844931149634113905128972703424800579495964616356725048605042428214255632882661264812297788973,5885300754190618167478526868709591219836968913400846458414,34401432943640362997688000956505647,212692057483963869696599867879135682098,281816538684193284142797183596667248179,204715715824816203021845010916611595830,117291082251855400330199979598382235847565120020035,2572472061417513208283254842624348873838564673990662036992871853536796263536206228384153813731116752189740209515406663274,47373851183566570331915,1780226579303276607390454790867211229778308457167685449585109638970930215848660216443084463284100744588912731362355775496765080444802,351589567945808242166539005720963456900,199442100288514808840814240042614217256408611609603421512677669115313178204134195208822662,4526148175439612583568310771591,33799058876462877134613753833921222287113357701130965735023620244734078458057500233144823025951731630685010914171579804000136,172635677713467540361149157146461561841765038087302108765394652741044154816078286111139839644324413387265029660681917161896255396,523346227616718028970491647633170119443988290238718030004149530007844756812967230142947082841773953687680333992009640,37766060430426614562606940521785830356242156223429864351604146067373073987097415463328303907729700703825782356016400196280279,26527443219770142546142685445794401102178846057603964752138536711967064814158724803357204483959315807205859119947988772954076,26527443219770142546142685445026707418399083036784952139003533238626270625874913836670130704495648031235173929450654564196324,217312814856357007738000879171947733829049106903824978482768749060322367693224576596877140558399850825654417500662333946571366398,3044700026790388729429030323484584950371373302621899841834134058893223025521461279429561318532318181233987745105176946162549833965567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17135254914858070173135683882897151901183117162095886166517223398872800231453885499152485631212696536024187175706144802409752322614686723269656037726317497002241518668843975239187617397961920718496111709644727062229299874569204575041079291760919917259513840975921838180206277223080845715085929191964575079325349343285327498608066582569355170380981131419037009486614138843958652488154125135436572031152222468112055560905763219903253460240799976201076723192009138172025136977267446261623816226903608453969212727686279282405394314078594312645975185349211898377282910446952724997584302126514169260706209932546188602863445127465309393435203011839826763926945992676024202903615730299894742699842270302928262492403767720148667330982803771400291513679347963421461652711336505113920379537201043793632851337262388783668105386476603716482488851711627700587724353526250738886686512382707928984321346756860252855465302469670524425338536921942860401873373005417051838407845016361386732991357635550009429887596575733307822151597414136526681243243878662262402932208554430603993632082328736594844282422609914434387052167666098953819691895206582372808324264869832271878428398232346486766661473348400161678639574888442769042912942863819322908566844346992089332845918784012584445372244915044530354735449778563084623626620513268995098239755829219224961449905837567118335079571350925854736806710715903474035106067702316170960390720059139505407450231130433233845778530263062408622368984558750094037894184874856527404546803283112536910947479609544071026320346162774439490085939072595640937694283429678421666964013070461436003406071523794802125487496735584209797584171797610320476856542087858576429799299038932207147296771906681555471350205034073533029264536980359434612128942088018015506327167724348079553960641424593183830263588246711648270571893726590680358297149765946400054712580788725310175008809600866706422708945601302123326194690540397058818300879208355440799332135887051534545918014546098464576178312087260620943171677600886206327971306252260655520376504547204111243472269344306236243991600245406533265289671910525404683048497158032920564167366634150373660483675012607612455311135898328635985740431318514248140464140764573697995695491168809086485354247881518304087603354306980726805231645202443950035799560725302533189941672542909454222101715670533534187377389075951042333194261751933592030365833187369826408999239353550502327132192220732361514504097656876867739136989861368342960287717472198277793717054593648118117077338334875713552977233611371328209692926781509681602184400655439808030958557389944212355734740817065073246568389058092175690084450638360329650187261374521487521528707687698552014249889261941153456430429129732502294044881141194283980268328143864468097634781847665795674322936606848344724525943397777056139154052349971334551725179613426763555423301435563251384575727223693085583240597395415800847852081939758925793218376362955574741728222634218720732797340684272133310272563215686929354019276067807107313984822239590274)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [671103750853197326016538056162820455387899098166209575894683804546756037181307642317157474382587067952822756950777935,395289707478435971530417881098306195470375508928236701618095249306538368703926552848623640547719267026628180980113901,395289707478435971530417881086866668140874550294651868030481535771880606202407387445421974427933216560380274681160176,395289707478435971530618142109615001482873410023665034536101894434203905149432774318862948471498081512013910092390897,1780226579303276607389703202145236948179601719808504812508185350830223309447728140948014053860449929080547088345994575296812007137791]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45061335075019355588828379212764326058667896462148622885402357512157703328011447864889734791796823990268470617542181244256620630684290992228619270740621552269926657027534503785022739589749492171947477210068538772070771302015780683377365265405111297806451227098908250470273003668896227368265636537379474356717435219824730823707931210694348458648692230240599623437398690663754331384264030000936494277100361702676791773525657519892966155904291929848523336795388731768897905613259168218321100347009177848991211694022954542827286295203377257844086472648656455367494688142032946846792813423240711602616642960301208467972803119458123517903906644089107109593601158170157482043847380674810133321588269064462153408935941551331315708192822287465374853265549809533745417851733558030202237622623184259501729575646141249969920040269423374128900062647546782269818970773661880977944068207124922433903568744783404722510338459643752529990704039361210367773189336389937581410692205287692777937836746323491709534937891434740133133583170711149607562655407999602341342840391900686590005085469182229334722684087093543544878492715282905983382453527828607233225617692156653825568089946840321611562405988116878130613681058179990500641785123032371037973994120680033859393541133772299997666587759445631367213925410972297552921937695027741050158352756012116792621568175537904677039495827845682945642127095175861403808644602708814793085136628231059521432500838177156631181128587480703936826484791470838349999396967510601760369669448639848760418410990946539269505281650947288565787697932004888429813791249189214470393924405234707054120084885530874825200222880390371339855361359558102183478612513799330271781293240389572441926456744256691828256200044852534421118199807941350675511612053936738484975274553778773371030528513841533276203559769540563734995347116150738759794877669303182647447796613543677350328982481969263110714161919339373485127514034090356251334773424207706948324949641582159765480836776282166335679359631940683553214328685190358783009838129295233857786579230345141616519756509101829958027853487810844894174844248467460027928911685099297780901383781999333732801867984743157750973140068806699827447943194132210796174427487490197024019980722906549223722406801500991067663541547775157460435460076363123513955461871644896566641081335028633291752280681156423971126146354172761374630345894981911252873456988539401635909310881753508300118448073115007407904209705478232538037572682419021717476567993835401842065262929095488355642736563182896314962086011231899496060688402010440072991040840600669874699396551417515608970063964050398265877680519472211195545941381022334966663629038390426862957000309227257891950148152141975909967555700970240457143829443675653559811498131980408978512647784235148)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [341866336271940487758216700514397758089289481516480075394680789106245908262233363472357186610840124182976016650936811199001633313,252573197228347327122024266126348165807,34059303969006086267202877566811066595111725277179874325475895630243140330167203177136,2971918885238945420609229787400217397993789497135037501624561049716126117522743987,94907467507473810509993739651610298838805865979507175552760510455443638072254625791295264130215059077902506149739174950258212759184007602869,2057533168641227246669561660213480853742106487271661556621949178118761451600385174470737175224,5890275649405061774409083740217487039281048630098281005586937636348135522911290636828601988435964228129628857,233962301564917945138746848550918660795,157130338400843564443795387540773098955725361029820,15653819009802450208125984560869031817950092051378607895797271557016895999897599161068843068465854,1924952130431845678145255036752474101682815937371508551688299474460598531003468792159780195980754709038675876922266839714010605026861781205910390861705061238527256778875600,11585384217220924134520721374787874115070438888228359717446662552363335323239689903542884902231080888320141126376976675155287231124579028,172635677713467540361295905217046902942558849034012739003096349454735736819839527785621664908982914616146587492822833259283063511,362783067045769704664212620532253100341038756974491878894866306246776771224283,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563450455875738916940921429926623,81921844586571939210990957471855078955183598844228729010172904958941473820673254967714227640218902178906299802336,289791906777763158809924283651164087009,1889952173773465671302795800486373540547045306159450571751106531528011746685395682,34400779250852296318503270167585507,1039012194652419958275389134082068758344952471413065668406224363693807964505455942482481554263,101246415106590427622988796318342677286040925285160868466041790,1414231471828746280474876127774608359006912023636671586308693872874023977041757458519713570736843509242954620249531225280493903782861,270789598507612958398815019928652935482822596703144233316041923007079248861882243293226056960284632377839625321477428587306001360,287712631308643322531984051814018167351983332669217773237191945626109897750146061480018374365885507618744464431440321369845375954,271179956003212031039557772901016675283,272548616055607401504318885647358974938292031255913249265370615502085419938807012794999765,172635677713467540361295905217046902942558849034012741717194337288871906400745859147789212294439992995212035927140123580779570134,172635677713467540361295905217046902942558849034012741717194337288871906400745859147789212294439830696321125456644563205997306839,4952056379684330959547406394328,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563460359395757817890760646829017,172635677713467540361295905217046902942558849034012741717194337288871906400745859147789212294439830686417605142361521006804313050,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563420735643094128804930477204443,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563460359395757727798976621683676,1414231471828726090639736055538048228905442091286632372736562299882202150729042426829681610092509059594125270349706876895470899274717,349989392016435062542046089149068065949245421727005413997226438318478371035307405365636253389834861273066908395219791859251520478,352697077264599920803353134250770296128382567308427109871416359783922337156211336638136228395795935079802641999674287534865753055,362850896945218139283254553382153659300146863238758469399628565279337210109601078910011134668149961855061643016378646318419125216,360143211697053281021947508280451429121009717657336773525438643813893243988697147637511159662188888048325909411924150642804892641,358112447760929637325967224454174756486656858471270501619796202714810269398019199183136178407718082693274109208583278886094218210,355404762512764779064660179352472526307519712889848805745606281249366303277115267910636203401757008886538375604128783210479985635,44375954377106854717844398761911525493766009476820543624044927446984619193025583622086534595706498559907179270150376667587556,44045426392711730418368441107895139973851807135338403014402603049347416297407427949173939990486640917483383664137864988435429,2531876961033909702747768433920346458314637990280508363354330028635703754300564890737866911199980220627525202432074726,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563410830913854188277688694842343,1414231471828726090639736055538048228905442091286632380147256011070438659645488846891687189573430367911447872232575175293030614803432,172635677713467540361295905217046902942558849034012741717194337288871906523351495669988830426767725685085975321433292539475108841,172635677713467540361295905217046902942558849034012739003096349454735535977109917318619953361113758969468989644350764663980532714,172635677713467540361295905217046902942558849034012741717194337288871906400745859147789212294439749566691173773656214770867610603,15482488200318428084148397778664757850660834519087231291821077961531698415890723152876,360820133009094495587274269555876986665794004052692197493986124180254034308361649759632916402067130372828304936536879861912937453,6369132329543478933076939192777264937639184337208682592922801230015138598912783758414539654051721663309349882261432514167090610058264706348096791534,360143211697053281021947508280451429121009717657336773525438643813893243988712112683481997050559203703978771118799089847670776815,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911072518164471823591446933513200,21073691127132268110509754054815295769355328251222258399971757827433975787853703462819205589693368579940052169656309693654001,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911042807605595135921685868422130,136959630461098288813875915304793230035866883996873539738455423690062021142668861448004017691797360632813115370741525810320278457779763651571,172635677713467540361295905217046902942558849034012741717194337288871906400745859147789212294439262709620431999598051145505940468,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563460359395757727814370052908021,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746498021051574685152726590454,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746511319825976332822947931127,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911102242026550527838520629896184,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563480162809609087260858094035961,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563420741687723136786292325590010,21073691127132268110509754054815295769355328251222258510399699376082996416742082390046379284110777327516090155622879664907259,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563460346096983416243090425488380,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911131948960420698158457294005245,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746510110900156718193773224958,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911072521793905685659334148727807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3683315140517418576040384811225800771257582520135880014807974019617305756488372246310388235653190209104674277572217736976804698075946321578862832288251287362824536616777620116248379355356749229566835363045634884719018163415267054332700537971908226170500547812073841134523322661096962444047854508609156640239613328010842666848629361139419371559859921907783452049823612741602273923322016426261346314928709311243832288021203145804489859470392983350654662720192161821933986443430584679730466468534581248526193356091528015424178129574183813169767248986445777736245062606067298189015368996488097696454467867017502674825856158153527388687680818411770287235209512587120421202364221255181546010515376251734134594359842808671063615554391112677527348964282419938744181174435066102815985455026703145130926778578038866339619297611513883237477740661761882740189853179469338207021836434084245726476921307496906441995209383270074632085771885892284831444876451544662997575712920420032223145714656375643980874919544536010962033310572038214663187917215658127478173239503294294305869630129039653678886364063654872915741110695376650371466910617068638874313663692669559611790320228676138744530230979369274066714837297252461664850158252131830792970356958677390607525267567593005996470901569140556477177173437618633776446368926799481788661986478408109684261076477707213996932193299092824716718378763522966534560190777666078124915407498288179437464190811992688738569199012341211759301937424272567589661545508288595074264558488560233102978140515565486946202068846609488375898779877670580908200331827928185005429311953453319368944386650158028782551499539117941095102465878615058084623215374528094716843160721919341828093333104873508979244146599896832113897737265300248554818606536686924405710874030777301191959152304201990392296961892452777927943385806863909499682266185503970966582469763552264479871206442336332294302327541574608999900140981810980177490475037318924852166179113392824167867277713466870261830851149261066411953135291195835235043573457262156330371885429056835084980653460453097322475094261646227793279882735957947804903649145555951060563292956982742060718990385521847040124896644103884312588772176579300581345818256141087171949918785735197547473067434370001153191770156246407876520254391926604410581725419792772298061204684335119173620607856105877630186864651748004850754116556728106323848209039683806723834394656364026038282175062038031108652229773814813201067763542227907247294450627670825191413876773992746656260538650161309008074352259895348806540967005742913289758859546789895496164152736442646897864035560135278064194897595716664695954957680233375076297773074007128010235678578905767100078791742815449089905612260978247547436099803113021908999811487013213513057449809456236798651058994177233938217887020416268776122360128602753917253007204674883434613918364967800161862651655634805362927266635555920160071613226936909053309568789863910395075594909514733302022143756395407180430637518981628312055708084184326392090168274209686792788491507282837923304702061)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911131942915791347879334241215488,7358114763638707541840009113210822681390850223165980924778994493555766163607920913993413862426444667524588743,2204199758937414010878980357165176025042049831986002464032994529072311814403927933216317940937,40891863459698679828946869039146188,4599946617810740680354914039649746394080794646607961307854422981695917060637896479082304951145201598304664265198588241106,172635677713467541112884647350125140412865393958542212536550035408540151949665149175753409022038296357831292806975922307009193175,41038415305645050379882729606524810477692253587518759354955395252416980078537215758579424166229409516520931960228,170081035165548048299589076499089973120114305254247529215411832852034430026369513110569394174413546849739291941798683763052615371170083087796,503645224518520789364185127288246931432920312631209034925586201010335788619469492238810772202313137932856486493529528,21073691127132268110509754054815295769355328251222258179088909845548697912807699011246871048029563060958514656671597288596922,22149352037471026675186363380868540,22561107407028650952431193596830081179428654938999263387651517202929228085221196161443079099430964690075427847171259213391315,41038415305645050379882729606524810477692253587518759354955395252416980078537216326506704948792846913451533116914,44994355649247284632823517523850489808015311189959239823184029040123246386950147234481206789848548499941432599001425930066538427738455690261811326792906313641862655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 374605821945641959604162346605535506816857521705783763401220630126809209507544043394377340855991039244964789330040682050177160431822003218761154528905647452703208926417551186511363591294014993437885490595949775643402163213603382756242019317642539487132327093549244909008893383251299976146014415608920840340239377674052073437370161754347919976814399184182558459432657539448026876844403138609118558297042295520874662870822968515275124879734264848345378216100544690114815375466897002735656039624087128603025770718229189376196507770584030107197794205100455614822423812480776151848350424937662579126215362574923833574439703392213304158728120110028908240953444900007251869651363569609328705906720857641823848738634024622085051264822822496926068796403486038410325979682439803119204043594283102315886911260896612780867638353764830974408334721479025296477284176968366679489108907352993705329280827413299994414576569544739815838658890572617105260293165549672358137015360836155505370117114729060509859962263336910665550075009807562866025141734446165769484274564640355911970866554465942783391618927667467517160074367936904653765875048034067181948378935598411816133400997649461395712161846160463814496429987917834546636988641439143310412327464020493708928866446459823070413249508605094527953680786680438290539847612536076464055003760761090035919694619087800614086417410204224627569992892168328097307469927418373908432576682248327981225718419456797197801944626411061343640425978130688190760758380734282127757688749417477336531938822842832404378917418855197489574397445336468334164683851384178099069715806471132898693676840551179609892876301546504444624244968432121321408149618089800592641224343434465625303606884833563114784419463339270176447449085712667674979964480097646296763121573917721838349649837971831490855382447695190392216968017944721820135736357474864378015149730958236244026536864180372760993218426883777046072825594895978278267229125172270514524199663200965718688120680531036001084026251396700902919008581101104790900656196638380537466548407354254318395609895925998278787591722222898046430323694828051345742262731396034854374887585053876371155204533805399678781073982483504139420453469898602459128340647242430119677808426247450048820151816310408217478773666916767786114604155584491284902989590588439101570132073887405750267487952352768508375722323485719650761864374554072228601552392652205102338727896058640921676419085289882727367971074177765455505970780297781866945384779794449811695169651091844366324874378915344270055645817250196458727723623459876156406097810963988546865026916994433327212309112983730348924434119511342249490666483887185537725405275155151319391218555195179990560449559071227222426496885179047309153759070212816207012068873147275269089465911776980770442707858914795089389150981582181904272975955529403805409090165456140490)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [271182714410918124272408408377535506103,21073691127132268110509758429617159260983346251990271045025211750172751110517531284657414145139253449808755510284928107521720,2572472061417513197083710745802875886168284582088399095950586330082381101082677832024642221287692851910199392260610696889,172635677713467540361295941055423768665975572496304300401067444468634537479025181591038579546375637760841839400071427783999465146,172635677713467540361295905217046902942558849034109083449316875863062647700218049359086016661665298101645010119369842779138139835,21073691127132268110509754054815295769355328251234018975746688948127764611843023603404054768269659983396484645220361087067836,172635677713467540361295905217046902942558849034109083449316875863062647700218049359086016661665298101651056076705551225257567933,2572472061417513197083710745802875886168351282855149280081200176301989314244268436206844948765498832075347991830802310846,21073691127132268110509754054815295769355328251234018975746688948127764611843023603404054768269659994277555053653353914541760,21073691127132268110509758156210818662609532469017706013234550470819588820188402616352276042052311424761081716654999769032385,87982962335773458423478782624296390675725520645250693347005863394262401919091110215525442776148470636985950860613799931556124037230280766564465941522114,314022468434755028940882655325693170169137902096177727178421929042345022001587877147859919170826029447215025404094147,2572472061417513197083710712428078449904131245432935121181948385634731152421568905784319826543315616752839397722019702468,172635677713467540361295905217046902942558849034086851368183311153541322071096381280778188824609495113355480220576038500362725061,2572472061417513197083710512179293832500965872320657021124583611338764478918887924796152175292036895909781816115105736390,314022468434755028940882630881261454162715560586017702772992539465280324112962148532775523016775717663680991500281543,21073691127132268110509758429617159260983346251990271045052178278858131035136366919621164005214910525174758617085485112207050,172635677713467540361295905217046902942558849034109083449316875863062647700218049359086016661665298101651056076705546825868879563,1414231471828726096796751031092226790700240973612749017858422153153821219836245586393224919816898646464543367395774844346574892541644,2572472061417513197083710745802875886168351282855149280081200176301989314244268436206844948765498832075347991830802310861,561516921119475180707386967729189598844839714372670666967431116322079387582392996024055372586717589418424102295807752,2040857530550633204190074135434526652632160246325635012067190165669650154451463810053091151723073497205345210202285896074266069280564,1414231471828726090639736055538048228905442091286632357913365294746691585813540963577913753369815693543425809600902541633519054071662,4679299420636222197724620271498281024177857957045436032520727025672638408320043908785995035029167117076375436,1414231471828726090639736055538048228905442091287421611616803847070209209960186260349632648492361457434727558922435477768180284368781,314022468434755028940882594210137485324811029722534586005019982747383174949318206115783230516147953111475152245335950,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911042807605595045829901843277711,38332820853851932243760082301042173501563846401676582393279595247222144880374192485958334380203899965889476405136,28559851261624356414425208422180755,21073691127132268110509754054815295769355328251222258510399699376082996386809797259251612828911042807603528974464849354532756,314022468434755028940882630884743263245084861545724230159244996892257018471855436437330722110307800452477218667472789,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746518573380894020597996169112,1121973292737317181963271498176866140453821513702388090501854367414888428341428735199576841559526881358331758102361102953264452285226159630821273,6807806187138308457363410762249942196472996095627106036824764245780380,334985658624599975632998432414508001181,49043762462836742451498804771554821796102667891846794980126696338719818503290257637158636923528588933919598033790320899854346421898622557023479554830863087530256294,6369132329543478933076941341461378215346746876654617508647760304889608963768044211292997929227939234947162183993477622208945712723947588012031977383,172635677713467541112884647350125340698321135634124554440014938441762793856785711093767378975426745083129159694539151360730965928,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746518573380803944207402248106,69726994941179289811010647204253101146365679334744899121949833369652545772808320510416052299620591531,307606752967838851392222751110707227223207239208145309048299664247573731977134,6106156725416290368671120177067301786337438337979525801910,21073691127132268202256426678215037753691139350237091421184261556105084276968793018202174842811226645100359144515883682080704,1122009390637441376829928000311589715825292899374194130370197979681313594627708497020471436500407590072982171967060826905718162182211524720961478,238013249382329415936446381772950539637141995573623361429240485595340086541842507104475129189805025713044209753083857954885270172626717209668472331573886238950726936615198887042404380301311267766809221653688114849791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1448911919292630268988719978461349013742326506371458322619539627795782515644397482891879384131369967355497896509662883843030307328023614096444632205431426419559568482927108124008268835084144855038399148135295332430279696779716067906467914277087260729350243314731588447654062075427928112644284203214629999378060726495441758841074105550931674560651713378005313689193218104329594201723772051297390510092274456212748301789724755654202732420065219895042082629359967952261629387453244774419461342510927611364718340653456124534548108000803782345407460727025318203963033557076716320137268519469438375873432664511286987872097643721799517147319233795079798939735206528587781941623682823933132127475184519324733261620152465218392798134395476738133737794604227617428885175487600998950347421142108202916417974574162787967382195680900071887497198608064240646067180414786673669598205433312058859750991621845858235324679535342968297917312525873693962154791887485469516438347117869353355252545298876928697774102693044039918187400838354629680223074395492875359169394458969451103818827648348232291903647360633725185101038330223261558297718564572887710166476908965286420832653544860453799170270568594762333440655383556647452357829287506193826028593459196555385554297572560715607663924220599413324148969779025818917702387597150353696122133252627653193851867965679496993003144679687693856573207956075770053364143431794560356470834652938446929590481019580371878779865007657241074378470469697483774641250400715502312646594208987111524019166146219630195106028755790832846042430127489444612412132566415541589147728448378413083970217769499689815699394101666400573165725998472783562787308443918233002894812260181371699871049013890744171375884349405829720052080027800619520270522179277573474498067611747046176093233531011802423435546858577573254707771281821548518605919213859960941304953327017199331821109830748692034627795565904910910936936580027213055212377026205182096702208662432643181571533995544514359212171222676029566112708111437409447229578462603579335774848803942626753171253450550992728154209176200084265721607605650699262383591941732599275721812506942439943824178641841170648225013620407968857277035724719380345391584781328695333303750538773021983795413398368216894917674447252713121376624243355727231707342232394246690960232839398707275774694316720338108907905703439939309033288712791837269214128787400088466500257712108327779116844726043008927579599051646346358518606136074132016634722757020019087363255235047508633069052851894147289311404632945150725745450441161854265102234971143705226058312492999084664543089449586450345576359973452691289694286220054686159237547072963057365928108210103986735433467458118827668771563500591301592756992535736191004917413365022495971875934607237121759439414285420339174202795776840253481392944798752612571777442745693045040947590181357714074359822926637149360792935807438595835975475244219625277933979840408835593397512409568007208)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [172635677713467541112884647347937589278237813435629103616638318377152026942847906763222799782747661626946726686245602309106149541,314022468434755028940882626807189501471499546229331747614595114529368875473891292167522637828634646018229425466878319,314022468434755028940882626807189501471507688412772950301803601647393936976141395517670834744813980761318769402423736,314022468434755028940882626807189501471499546229331747614996898089272955063278409337229986053151345978811781409253837,314022468434755028940882626807189501471499546229331747614595114529368875473891287515062353682053335716942731628620271,5986787410014250787536475191840183468256499163429536272106509872874863481282884434074113499141462628218422594766452097393745605658675056439501306074059189103103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 229350809115886279862275691235469803431477065146398212083489370265621748390231406569203157857846536921745074678989590645598915862805689013806918101651573610814299560045021128354573193617355490918913445692538520859608618834537925527676838216858803865845000797003485761400555314854111937990807632996282772720943861080530526765975367753418044814909626076865853177068302732442967705945445153322290188874074985221727559875657486133229519281079456810777043965185949639410332674644382101684415591688809841885461825336380573559788083116992861684598614250727934375029977007493519355716439578081996441497654758472612452292017249939771946094862839867257611670217083018960501944232885272464365782023511601199104181955034330449838778141279723037155125432576982668280911075037646327551201744553927745799516397013025870667660728519615971687275485875023186147243722678734259152554062416887893053704689494105382162972868771443693895113019173588919658825707320019986021945967448051720770821732857120243312038726727305293087715527588487718316934308513683272520119231427500511570676581314819325341271955783369754754445955218912251469365812427387819528664199935179926354776692552310477214313248173394888251135389810131945197221685403080711174734413756272861481631578612099390084311654829898229832753387314512495986607155643468302275477447115267262558222380542283544558056279363897718939397084035745310304790297970881607640355151785551297812175234788656693667715982489769893152943472211969984993921331778134431789911603342033731390400302323012532058850138813857514021027561108366556921758139436142491600937110075376659886207697669463755831867873577143027714124965420923903751914336632773626438263796986248593639900643914334661369025967269201597567240799085015743006386987257469583723839875954643798443257919132209777770804628530773540049913981648952640931105334107316876524620334009050795767063174856582926222711264528642176055718280883959888798428399415016985564234185394345836469008676747526204257547486597095583345049196226288059652105203865328973644289172939352049177756163851288397045402119786072303913942134579386975809473544281669988095296819160714139609615724221280229767543996501328777739119540170164700461196429539638147646148632521202408377653448909872493458160443534983849017422824170106480661786905151772388574604100959149608035909282430563037952116023839343681778666166856132017868626661945917016468009399914619969318204809749979096412498144794956465937629232297957733900434883450336526804445652682427536302534901821191439392563762074764264472507120078615375070362808383053126352321923271518316503956298330015278273684940462383835133855842211074256504245078874828901399772807631835826193872263521327516801450434369086191242213891742)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24214229234569233267514989086324689098884583269987570304738759064052116494487528507064089009550741139200336317707811863388824025599945282,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563391021454783434932302643309123,4679299420636222197724619907247863731853657159646328503110932030221356086043883674071168208984613641099782724,55769548285041844138302356769945845770881250616399829346141040644188809804,151845287534672317932326066892594494089736431056062830533263974497840839469909060343880423019281279233663636374198432601803180863987703196247,314022468434755028940882594210137363811661724019382270859016624771784214866314183597817475292115630011089235419966124,2572472061417513217242234178535746871914860059350793913119736230253050112653848708688647197577699831854656626953814125229,379097008434207289151948820852139211423467596624537506357457127580433330132183011561043770957707498438700448508008962272580971182,141425327583170497549410960780457129894935656516936421900824899473827868928834288485131682809704637849897697127064013886822016114486342167251,314022468434755028940882594210137363878362490769714707510417501370759779172896394544201813209086478298154414836394773,38332820853851932243760082301042158668415737795357789335125540500324814026859998009884381597266037734152605903814,28559851247114885305740639739620298,38332820853851932243760082301042210555032402342859117935994798027352657926769285490938827007664124445183612922874,38332820853851932243760090756083627379424938850262959231161019108241958783870905473246548521920777622381740010492,154208865999145605657357600560555240446,489452971174184934491785965773139283515581933675234534895290752252290176297983]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 228948347680808296937713500136090608861309136949413343611229656004508916247585798350749560486342633908389425273274582274124490977118253233716423299828230148715946992540565620021982523011290660628660208538456362617377334828158157464050886312175759843259806445053641935267413120384706358958280132816260077171453481200018433438247154039879008944369061184891698473501369597307392089926750710012736291546414994490606795563233892623531235164992680104288728718650316884396359041417957912694607066112299009328641933509011553983633920437302520436322307113801589703762456544560640681007437646852218128557606748233791127649594945886036610544968308880528212532798373078486815143764270820615271702359386919011944972229404427225377417301064428609303600548493143570354291545542466608801179624754474617899831770379469261955763381184086071713277316870782619210144065106778241373462408653094420207766779779104193826141057673393926812012168668849277577387896191692969167420740682813400374388756383841543724566126381818013381401784065060191342225001357250573656312228977012625966952945291819440455154340125241219539720192991804476837348193341764347682451660194929204740408156762129351750745045214476020552570350787082758883247552121623136065866257757780661940045354798009441226882303461789037774455554298612453923612227147557311588222315553374567340953874268470000765902460750761145584244133557681876368182645048635030106239282431695049464742943470592494354756220595563841426107022547311720648059537608912293580583313577898036943440949259393749593009543404148433074334871963575906592040592207844357668133941983659593522233097806870803394584639427255284761355200546033699424251176730448735209563725642744173981586997897423117386863384921776194508055717368522182861926257555632073960920490452697030496614299938529898465456885582807389431093679471501314901346932997197078043811247316619025057177666596292152873569696321159614565082587851826536867373582872224765743427267711777104091825743532326696057272510997052910104844439209611278835505518831856162135806698606644639329226840578920338503986435450156133643080290305364992805462103789122812603743027374267258890414031088504029050963930958519047448374845300613080792680331253646072409261926673083154915811667872522036962404797565908469102370380492062279097808784281688299515652005596854266886830851210527929349975104210018790115556934396260704753508880774271319116230177768184753618480150540226641772483108052008896817585475349902615795710270069252316902401433375069512068762684026715899194749418350014186777302749692755155612121952384993883303279452203596687372549099417426478572511251665173083072556246116697603050114567829505024476577741961637219808272102886023744687655584883368771831525680667132260532304300717945793821756624178224561066472919760659584993438583401862784878325)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [21073691127132268110509754054815295769355328251234018975746688948127764611843023603404054768269689709674201181238469802961922,276204969003942674921429110133424127138316768805085190607424738867618179080499393883828352580204690248752546688010390970105441286,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563420735643094038713146452061192,295158765741096683352043857613745708449180618608794223446364204220758674090458102617365175503154478893310970385959592756334668819,4398208346085200953509466831627802294009813630346197142319571372920088562312498393414387829397561202275927815885435284500,40891804031323239213010296879459351,30831689111159943445793494357421080,722427727920207195329427281560214268055168200289703608827151559707,752046809951988904088216726846246577144857445871108046367426522140,314022468434755028940882594210137363811661724019382270859016624771784214866276070643169746518573380803928813971024925,38332820853851932243760082301042158668415737795344624896932459787240005387909016120553869079790220649547608206367,38332820853851932243760082301042158668415737795344624495197948722492436502418493035263218449239472203849399381024,4679299420636222197724620939290712726772226085610466503105351183999989332493004339096510882777515156366797857,308697191981920974057205398020732989521338884761572764743720929729145806666336311114818956474411736831407382276921091025797229603,4679299420636222197724620453623489670339958355744989797225624523398279569458124026143408448051443855064673317,314022468434755028940882594210137363811661724019571020107179387853585954845975616379100510434581304526990528548547624,314022468434755028940882594210137363811665342743323412414869070890629406581789251274293519957344003892558484968942633,38332820853851932510770699922571799879113582790886900523799500139186283059613136379009800729379808190427018931244,38332820853851932444037402831098621382842363207533313284568850146542743368944294140373701922502544670624965569583,38332820853851932243760085782851263281558517296440475754280062779942606382941115642153526437572065268556940553264,38332820853851932377271510177272086117896510021424960622777527628565184083041518449964591316872410778341237435442,37682762693105587653467455813077757503960941344012416368460107209053687118566156139079632339482452156051530628495152924175414,38178554669698274102670192749638371174157067591754852233714074576844441271055195212829116674472626166750766169658768744361015,46359122283477600514700144686076624879745347611754308675073829604161101217944365549807274491524623772599445424003157774675001,38332820853851932243760092745680181738272870935560301206936475134229581145581950553197748067420647725976550222906,38332820853851932243760084788204790461985232985675979058903871514282735902755157675934922020702322797791980661819,38332820853851932243760082301042180912257557589913089501822635803248247489653211086954432905489276472329773362240,37682762693105587653467455813077757504955587816831989652770871705347328798767068440674327774363380109837849622520219675241538,2572472061417513208283255209808239709935443879763830496548741001528024785745165341606724186073623991477075760499929492547,371650874001753928632502449963233020477466430144924744950138579297527557648526325212116283715337278912678105329785217226664684612,4599946617810740680354914039682342947741595371051814084293674071272812730383880756359816211637336906306261169375555988549,1707408694975643075553746112243670037888441985725476993714090188341092533191638267005011770714816775956494882067864422127972625792850674514504775,3111244093995536193421037920006560648245146698459251009113633244426136768099582343132928101988986870195440622997257397630629404847179,4599946617810740680354914039682343445064831780838456239675922218093652830840031553707533652101313799465758181908931521613,689573441257757238147193723667817560209420262284526217884314079279199227087683621001515540330866935809085638547975248,2572472061417513197083711012866446496557215470664828178914830965111456577909419854312884664974302529420167632319510850641,3044563959822368183357460070148079835192379213182005350746649299873791702742654107876664858621677529520590976776434623423110187166804,1414231471828746280475477391371779323624134340463558362430969366933478474517587071243005655145641271789240343361648916627251754282071,37682762693105587653467455813077745287713326491135921881147798314927456521342627607401049040487266091429790603443332240747615,308697191981920974057113651354671642355408464943877988102629608732697890773585024645183677749348188979396766250190475066169470049,5084118469952036049876565270755121401420791630655090301843862346526650508871586588012734596067469205902829783268014009444,671103750853197326016437923620875241238289134501495539758713316745959045007294303527415103023889631602457531677518950,1414231471828726090639736495945781313075198007914742203967286895533517088621343041933939949443400976950245479825952632830979559500905,33716426880364096059744764420650749489686587072804534859152463357655330107511978890451394625427164784618157299966716164549738,2572472061417513215002489436329430125567571891014297259947337200613761225716346068388558645674300266191056570196145843312,5094205383538313027592375186838558733464943044502968274769945251387099022883763483906346335415662735180927194160028560497,1414231471828726090639736055540290708411974037738970091306127611892538700960957331670083242866963427703966957623183868113640306617461,1414231471828726096796751031056384312706058239715602036637895856066143930213884503974640576977404926992012799229191678207147657768054,33716426880364096059744764420684124287122851292841957073311346154400424153613380040289991577044337140474823472762191461067895,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563391021454783525024086668455043,2572472061417513197083710211769445284345132843166779562877064190130456288184533570708846563391021454783434932302643309701,621851243107704227001189247888005973710418949004782080405110450065962338368687065454074241134777443668753563259088024,137809479518555691643499157104074267919956560371378415474090210535388900673014595880876731122571357345,291121297052634362819298852684756266146,166838073610385769698006578824107371685,2384868324317345355950835000268495926439078,569894857434580310610264024203260278789030152680964209038586027385246357671637894960250916308852562386979665854114585861375987707958756171453556358629141671,2572472061417513215002489436357948629479155013041364929887185703108620103427035348223568283248061015822155692876880784552,205818786690757669599286146403434070651521528688184294632703561141879027940460429547620352303719944270312826347253581480222127699943837773162,4125861679255722306471405497239647077696644248896860863289452297359899311406280932252372037581205928692722541256960486764,37682762693105587653456256268880836085582871330321560800981211750608747104713473445911617854455718531456102414720926990052744,4679299420636222197724619421513935384328092992594573957607397806223991734777034381675266450964928725633838579,1414231471828726090639736495945782406967558778910818150517778167561464012767943255201240849230238060204898030537493578808854289952246,11585384217220924184958984446835924195193839329281353865735114078418253577055145204199319482728628116225812151049169228653117510774795772,1710460267667990131019140900975546257064500606914757386875090517089621622815543681267094309161963268237489519144572490711223392431883797974330879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 472975822907253893477294116218996696762019874627864066233219343702540333685478299051938908079969479329291430293243086886684508556467599050516038912421482767824178292658653867782896424375585972680137261893285832889774570804609758769007704729897669322546429889055154248087395797856513638199241919209589760471789644756646336667371463768124259500115322937943535584612467729251030002424407732431350329045657142626430265194070207719729773068170324776531214306582549944931285885775064944463833562910880694935252825522436677904181025115286855566716865005032784582368558595350827095111809643882748422633431807539403080311117345137904664483504164021721773682480544263681464753604156066615699437568742975627956327744531702489872632825028051190936451448866772069049670337847897627975750662548541759822429311972406965176589409473986712736207651375000604458093774898327956787421419010776098593587175203003854447837782516436552031743004554659569863595369181767472856329099055245823244271548823306623460639309033166005882540060258787399476766723160594704715877516603927818571042147307089625498617599664337157096772684652013562787733026653547791903553113617119617579697463926016382864089545787986397056548835787678318942717046018319846610270084918511633879639430824361271681851871429441168558067508700102102193967043785454824227286202934384499887313520786377938710598784508025657583185899795381980492387086428959381730434286811180976116716942669544016642394125666280977356328124126119350119881341397074437276955667110770235723193262015029413257326499138671440452677218286573596837334738452497997007189500170408264636471670442355311009256045073543448250966108331124840989136732352797916677973846591747109619697244483642832502089057012734854997681362247127184409014905976995998925454052407248190145427599477505131425171635292612011185169454121958734711520094845253868857164166833598200165942223959809927485252606175744667306308423119713195096793715052036482959461099678692787524446670534449989092725152763891617590531314559595931446318569912961006482777262594643660992078201183780896649064778664134301140662002522719663213311383544842069040454265805738244610673607006180563160376123585694122888347148633498396790783203643795473408592111011782823211494373222784006141536119957661724944725596028210817596416771888747013532306795987657118279724161888572969537756065856425291681764377238791444246588971478655164546813173531526727197206906734439776599344129403189498455165866983061991606326871781351695456344039645418262507884235477943688277653063970787194011582570598568509440879060158547626602087504151973738651510002934096656690610046750844679864316839644024105485868402346608004767020608215982964976048807619449946325755175693715211507518976873172128802351106183909921986485115467882607544240736478471956757411391055393683912075566053985052279387508733799191482265532343050387424482321916995088455140119043898398970313262270087852677462071423772353485355324859738318114270116645396152611917111440565600706319750136559172615948691560474642876817733141186902043068194015526864579823267412109387440019818521742000958851941269113501641167316088203077802771487816055293022633758987835663466299595259105833405591665217334478558399482680346630527710509903590841759681095233079839507998829476934643652063505501552701256040086715975686427509381)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542558132592495681081727775315469737914135079828809496802517577116061649704794344049161465057357643]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 332 s15 11776 (Replay.Compact.unpack 332 11776 464832425649473569008571555041493758319996554552797813130819018194579063145349372713703042877201894973542863251128525929895601275991978147878149361522876341644939818250777031942612345727508514913881519096271030628038290641324064986957078915474951952741821194147991870662530043118999639022857708867867997193171693776053857550947272885661196195413717445541805807892797403305953639142180385445321291552488343319017473315450358825339727511455832976683728267115708799411113892329374839929612836311970776950525070265949511374465078171025441093404932647567959256717553565132448624416164775981596538708602221819836448860332964420102390448710801029885448828308786145802845705611782240704665669278371245322711517936319963829392268044655808216528117422545523100378538131479294882904940788413848014842455548160076405256663097595635317768942421962033064279571648139733070475190285535894814090537024477175875512802977171095835437392646320980745528355919958392509804572596501336269738424347747081822260430181242295692052196356116569495321919587533932239595042504206496717849879868415440748945490764657151479283430470851678042453432145257122405696010200909897762403800235602738029496961681111286750139873557232778578658921242661863694591276197382296281670816674443082029286415773256595339430382482227533333778451334157707013374730199207720615605608048766714321645783367355336447266318893588862400892561172087843396237893944661105576569069063756077655230445916540318682259858497590679178086204712547689338037711893061708364867457762869326020193061183371440953926649469186290257942699903635513178448882856323555169325773994551610509215522342345307760103132541319964838170790731749471200224776599806847547211271688280961830574407978665927333151317731605737666144762745365781712981371928271822587091046909845359499581057549800)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059990493449229603316466121125761490765083005081552831100747784 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12107
  rw [show get s16 12107 = 62420940194195059990493449229603316466121125761490765083005081552831100747784 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059990493449229603316466121125761490765083005081552831100747784)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059990493449229603316466121125761490765083005081552831100747784 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059990493449229603316466121125761490765083005081552831100747784 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j14.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b120 b124 b125 b127
