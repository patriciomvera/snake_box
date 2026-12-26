import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934023614467))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4309253))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 12645390409731)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 4210967))) (.fork (.fork (leaf 4342039) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4374813) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53328528777241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 4210991)))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 67623924949019))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823216705591)) (.fork (leaf 69823216672799) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (.fork (leaf 57730333745223) (leaf 57730333745161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 53332555735117) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 52232104501263)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 62128917192783)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 64327672045637) (leaf 53332555800661)) (.fork (leaf 52232641372183) (leaf 53332287348809))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 53332555817045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 57731273482311)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488)))) (.fork (.fork (.fork (leaf 4276585) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 64329148555315)) (.fork (leaf 66528306159669) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)))) (.fork (.fork (.fork (leaf 4243829) (leaf 66528440377399)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528306077785) (leaf 66528306077753))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621024345) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 4358527) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 80823031193603) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 112711552835717) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 4407695) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 134704470073493) (leaf 87421711769627))) (.fork (.fork (leaf 86322065858587) (leaf 102814874558491)) (.fork (leaf 120407060602907) (leaf 87421577486363))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102815008776219) (leaf 120406926319643)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 105014166282395) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 4489633)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (leaf 92919941079177))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (leaf 105015105871919))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4538827))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323589)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609573945543) (leaf 132507191877839))) (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 132505178579145) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4506065) (leaf 4538833))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762026697))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4440541)) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 132506789404841)) (.fork (leaf 132506789388457) (leaf 136905372803273))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198964373258352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 135806129692899)))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 135805995344051))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 134706483601589))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 141304224751861)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 141303956300021) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1252872095844639916863203786938) (leaf 4489723))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 138000856997941)) (.fork (leaf 138003138699351) (leaf 1204235))) (.fork (.fork (leaf 1204363) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 1 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107044875) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12885426211))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 16107044899) (.fork (leaf 16643981347) (leaf 16912449571)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 112162266251316))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 16107044931)) (.fork (leaf 16643981379) (leaf 16912449603)))) (.fork (.fork (.fork (leaf 16913031292) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2302091) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3481611)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4169867))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2531475) (leaf 2547859))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 2744467))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3776659))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3580067) (leaf 3678243))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 25704169524) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 18859081782))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 34159902774))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 28522840128)) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (leaf 2236483)))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3121347)) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 28522938444)))) (.fork (.fork (.fork (leaf 29328244812) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20738375764) (leaf 21543682132))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 25301778516)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 23691182166)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23691395184) (.fork (leaf 28523233392) (leaf 29328539760)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 21543977080)))) (.fork (.fork (.fork (leaf 22080847992) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 28523298936))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 14 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 20336050300))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 23691493500)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934023614467))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4309253))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 12645390409731)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 4210967))) (.fork (.fork (leaf 4342039) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (.fork (leaf 4374811) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 4374813) (leaf 708149458509379421723259224078)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53328528777241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 4210991)))) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 67623924949019))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823216705591)) (.fork (leaf 69823216672799) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (.fork (leaf 57730333745223) (leaf 57730333745161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (leaf 66527500640329)))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 53332555735117) (leaf 4243789))) (.fork (.fork (leaf 4342093) (leaf 52232104501263)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (leaf 44535523156041))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 62128917192783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 64327672045637) (leaf 53332555800661)) (.fork (leaf 52232641372183) (leaf 53332287348809))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 53332555817045)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817037) (leaf 68725987057755)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 57731273482311)) (.fork (leaf 62129454243913) (leaf 66527500755017))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 891386950410734484999266664488)))) (.fork (.fork (.fork (leaf 4276585) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4334095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 64329148555315)) (.fork (leaf 66528306159669) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356)))) (.fork (.fork (.fork (leaf 4243829) (leaf 66528440377399)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (.fork (leaf 70926621024345) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 4358527) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (.fork (leaf 80823031193603) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 112711552835717) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 4407695) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 134704470073493) (leaf 87421711769627))) (.fork (.fork (leaf 86322065858587) (leaf 102814874558491)) (.fork (leaf 120407060602907) (leaf 87421577486363))))) (.fork (.fork (.fork (.fork (leaf 102815008776219) (leaf 120406926319643)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 105014166282395) (leaf 1030033819615609697566438064160))) (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 4489633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (leaf 92919941079177))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (leaf 105015105871919))))) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4538827))))) (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323589)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 122609573945543) (leaf 132507191877839))) (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 132505178579145) (.fork (leaf 1148876064014398190837610709072) (leaf 4424145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4506065) (leaf 4538833))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762026697))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 138003542139035) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4440541)) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 132506789404841)) (.fork (leaf 132506789388457) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198964373258352))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 135806129692899)))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (leaf 135805995344051))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 134706483601589))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (leaf 141304224751861)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 141303956300021) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1252872095844639916863203786938) (leaf 4489723))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 138000856997941)) (.fork (leaf 138003138699351) (leaf 1204235))) (.fork (.fork (leaf 1204363) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107044875) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12885426211))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 16107044899) (.fork (leaf 16643981347) (leaf 16912449571)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 13087703092) (leaf 112162266251316))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 117660629778496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (.fork (leaf 13691805772) (leaf 16107044931)) (.fork (leaf 16643981379) (leaf 16912449603)))) (.fork (.fork (.fork (leaf 16913031292) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (.fork (leaf 2302091) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (.fork (leaf 3022859) (leaf 3088395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3481611)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4169867))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2531475) (leaf 2547859))))) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 2744467))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3776659))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (leaf 2482211))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419))) (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3580067) (leaf 3678243))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (.fork (leaf 18859016238) (leaf 21543370798)) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (leaf 25301516340)))) (.fork (.fork (.fork (leaf 25704169524) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 18859081782))))) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 28522758198) (leaf 30133370934)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 34159902774))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 28522840128)) (.fork (leaf 30133452864) (leaf 30938759232))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (leaf 2236483)))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))))) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 2891971) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3121347)) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (leaf 28522938444)))) (.fork (.fork (.fork (leaf 29328244812) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322456660)) (.fork (leaf 20738375764) (leaf 21543682132))))) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 25301778516)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 23691182166)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23691395184) (.fork (leaf 28523233392) (leaf 29328539760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))) (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19262275704) (leaf 21543977080)))) (.fork (.fork (.fork (leaf 22080847992) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 28523298936))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (leaf 20336050300))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 23691493500)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,37193103907136902041603,43893531317140859200334999466348549,513829190448619188720341000,9991822859531296430643897508932768241090924563,1862084285640941804983915515928,168167544608841383135934990779227934748,29856945013238511299420266272559133,2416720113589386319141960028219,1726894292178070768240492245290731226919033146397720772603849462587673802971385938,249914984625695158228834904699001540692,20771693305280312827445610525757602,1911588589766211018007340781744,2535586541190792238241093783729,170826244593452073187050580340874055863,138917388887300052130887315345742794964,186104251986542214890497141950568992982,186104251986539797038821883895200616663,43812223327097941176297247495524627,37970849813664040400864413412364618,8377999082247698112527360245771478845400386710878849519481315237318924303161171024639002482413912,180786690887054981592196098807461843289,1927429783600185647612524529085814716567898,22717804197570936019325552790081884,2795589178279578608743152335584827031729545696354209436000,43567507215594198805125342282715490,252573765106100831984798803976665862501,38133128897533882366373584874181005,51427706686324176493350459983119993995390011595059018532164034,252573765106091158954712165305969709520,24502874215652749248897149037777365,70000401192138630188740167631716402754776559910795571295414354342725770940865400156337038263507325412,310731275328067082968666600,851205813092208879915104570789706439923850146504615469675532451153890302072800546408125993041487458472447]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 98767354383157609237863994583375376347771493362737050555730430424148745399784811214062332102107630649861566770962430982793083414322155021417466523657213117837119048630201361142084631717461864567514167134306101839067116541245364610557365662337805875776678688723182384198440734581758103186229477428590115965411910016748417400581852227080286228821946991066649385107681999762231972935236508628396011714948982738684004781018748494182604041592824841622642929483324965151988435864186539126460178194987751690620278022790403145125690141012212624819091309969153574561168156708765999518381746095644587409870408345494515969701300369220009865414954112995871526927259818829992427012352531217953150348387627731491553673704164653992862979717238236919686653673722425818624018418421733499969487713705658873316892409529814642363813392633044916301146721962310338086015055413388475296495146464404460770462655383152596511800419049395620128613758528718538390629132935540330385122841000669203189646072734546303771212991814756969042699083279047630422179958681632743469924274642062243920401157520868288090859399124351454435672512768042439061336752925687790102477685734387443037764770706381180296735248486990755678119640047897720715735321910392489422694692231407378702323834048967639766003618423324896852780963898929415738151422781341589216990302157971980812469413188418188130419134757316509178982939476326954797707639104919902484355069247344028805984278539848765840927680422549638119002084073715381675381346229273058851632706997219263549569887395640012585239771170446295614012519101865917912553668202254125862430755023748394482964141090465119858109335887668845419456252169886647460978856150546720002170743912943725274429442168416732470546887770923960896068420059796165364381519334894467333792726422975600153811058213888231778338771274928109246200270123033037944602968042031454913747010029785187666248251207206006343339069991731106846178220455372139778836497513216179178145730090189628639007673813731000922813973119681886200716349551313350743543408791179034979480505203917686148878215868019898573816290611712501555415124011156148903040211929731514783429650809279486590969075387835866583506012716661464890254318824498336607662985024083760203610199127965584136829599346176281135955372011900418283415646904429621173737981401922935826810446572502510385418596564309638961928800840767123779604806569651965155406819204337134936445808926488631207048386247807312953348454663652378570199544995942891358059691659784176116676636410914129191250934986519292370292652342988506036833721114215720462338693388516058862843988147335165593249169027255527734483902078877922334067977143620763605475511642522706266055318974572974274379729073621338162338871439577264861976749333627251630081091191583753636745218449514626669587810747134071163844659986661643584064946963495566236994489055820684253214780959543098191948496952684998725842271976580466221885969194551630)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [180786690887057399296261375476134843005,4536095224758256227553485591166,32886730854116157514563312765433374896712696566499,36348583891762914624401709066097557,249914984625687904231195323970551976890,329669314529127012267222960764056245179,4660951425692827997180134714568853148447534909567275019467659858346022199632137703142968264821137265230189502,51427804789987323114912805859348814774837757161663851846210515,40161567950068951842328705229722582,173312846941672111107910527468327908139246001914651337697884063298531963864767391647095608208149259025248345670428233599358702591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10171769112027973317060348787652165115991618889332587550283261898355563298826051560833895472114961915715548347099285840825825845914565001619883129830718883783135555087513911388903091936554831241512969934441723458245063050861134654046203307815380850744646902798029591600822133858314041983258396268411007507858185540105235764426364311696795139005817722606175865802262516435210557289190588712739947168102836821879074250039290271654630820702778304431308093654960698347880288576914468347607696874275626551917284435522768548451228012019633927482527604568541471875738036145593874732674525531749872034047430782312317331513426411799171404747650619251272977496357578211132775495445118498711472111940602560400711881467305052934343325227036329999427979668296025067690528629859047099038819807834714950325667328437425812379723616195288220902186446417271161503219899644849276677287925468096208416236791190144660428262095068372501474732464172498517963933582879791567989710761169882137753620566541459531198018635496791850098232616024111020399542094252776568322729874745076967648348889035975977536039589054946574252084301024209321391667771478456144385442558586933292404645920338251134806299747257005316875066747912748763407549136826271288076717396121939233056640334186562223507182535560224504696168892321063409102518744720891003751645385234927150922037480135950114950287112115170254829080197332275542307842128655009596672284273546277635986966714601830778715303839776168347110285196248151171312570004794120841196014223532504103678968818316394117416392843707707310346240540313777121557540343921474458325506259587089406394871476893863427125938693197144881012206846763530877390762881274730528204345435049523259866457476390423162430229890168441106911369929464835203854921195228025399164299879901579843696224254241958801694423519585745867933389087733995034063807429416931589491574156410008006308598907622064074090624993808385805706569565429192863288026158809163410246025750380140856514917646967620499243208050060944976519031921098853743281820277676547142766272511739381686318166869714129818527228791256882061571357670187706048244096998950515279846909617379542671961579233329684860993979368242222250949758095385680368895425588712085735591340823856163193542724447186836044466439658789431601729422485991938609247430283954032026274158118523193674253380789909458891531425395115280929549915179358810101240891214850330064811033101000080869105116747085246223753003010316779468908535737000206810736390994905665242434870815645915297518212069343619846382920486166955078821458609650749957180992197953648439650468313260991410158346281240947313107760877405150091630991736923869732840661457377796408462570291851287156162748210990831959181669011543000690338006154469242399288977770164122169650963582629064659047639284988461928483990442999897781702232)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36754123136655471211105567013672033,22068687851214777970012097658524773,2308629783299049774904388932634775343338600,233962301564917945434038904101108487274,204715716399240931661029344854877541484,43567269502090665129625028923593838,180786691055414826934773596026428462194,180786691055414826935007800800579949684,180786691055417244786286724495748371574,3169205089899514502266808702071,34400878286054996355003299541554298,140940973180,101211739261,145237709950,143085245567,3644650234838908657026756777088,281815159004971260743622292214492959874,3644650234838908665822849799302,24989711405599679413259709092336782,147387618447,146314007704,139865003161,146311648414,3288099321908733349556975441060,30506011848043778176203174583112872,2991094064391856910206391096490,37929982867170267763892,233962301564951795799709967101868381368,233962301564954213651349200758264304825,2206991148294064896001969964121238533673771585601999574214,3169281252668872079474821174475,875470296023690601510200566946201647216460725779438018569559479527,186104252075671479867369263687937561832,43162096766047774152942870219265257,751328401830199965595201289394025873053751355124290794,43242750948432238402841872903017708,180786690857339584946068513693184038125,253903155380969617994779996593158067441,40242836255903469238386607995000051,289792231345834419250932274953537066230,212690516010896621932307325074059302145,22717804197572706780649241734026502,1408686131861999970442133991251386387738585117037486032816360843844448546599282979421929378925893541347120702599233645316975691404552,4912455596463784758257670165770,25962682735907564155164629111149836,29856945013238511299404873109771533,4437082994599965164110731023630,180786691213871151963536491380830639375,149533594896,42594189297145527381072347183256855,35374632025900666463176820036080921,4912455596463820795857493038362,5618723658711619005937404446344337736594032939042620374795612605074712068083097640306247528448113501343076058351928448285,44542568424457712653901311507502367,94535416946567029599937505743076974690160443215285801265582801171425033776841551858695338495815036068554670111581450703365747914402628212004,3268289863133308068728265839909,30506011848044368562085525836174630,5538028350021403112510656972219243615521229633016707140019654500182816829895071352974071111158109194110704084227780089128,20991059103942202372551903647126049609722182363605481995658034247989021796611705007395369654764364260081301386934657755485483,233962301564954213651421278145123489069,30506011848043777671793419247850798,1916619174420104918231852760711298420086063,4476666848432088471460024292656,253903155380969617994779963607809234225,20991059103942202372551903647126049612209223526713908386392385106296216827357957840992318250026343658116027968411996069664051,4206555756632840870975885534865398035941920184533978393562176619401716562096257245613398079327944912715860977663923557684,19262634879964618208950748042980069380966564794913003778925351442493496408636970389982657905104345096621423983144926301611825095612929335,2373971972710146969380657711216042335409466,1644360053834124834132871930343372253205820,5497680695676295165803845120866903973106773080948590149977506297672040373104677842928220755968013828433812563650297304384,34401264537855543892709526683784515,42837340469862738669863241236419914,43486615319706200879726026239841611,5527941436435126125838875423663814268509074320708307613018490587006501087425187700677786912451765443645952053946852939086,5568289090780234072552249160726361329045475973721264230406469639452448706519200844343875121096767597262138041008927118671,45110475893359959425771834543510865,45434994447018386152554990564087122,138791064915,138791327060,138790278485,138791982422,138792113495,138793686360,41944676733798531495709248820712793,41944914447302065171209562179835226,139867362651,139865527645,139865789790,139867100511,42269195287456958222492404841289056,42269433000960491897992718200411489,145237448034,145239020899,145236661604,145238234469,145238889830,145239283047,5457333041331187219083909498094149494448426326990793905243696395290921591707045065641894693868104886878332110103631730024,5457333041331187219090471383804356912570371427935633532589527245226092754010664699262132547323011674817626576588223124841,146312369515,146312435052,140937827693,140939400558,140940449135,42593713841115384949275560861865328,142011307378,142013142387,42918232394773811676058716882441588,143087670645,143085311350,143086884215,143085049208,143085180281,143087015290,144159053179,144158791036,147385390463,147384997248,147386570113,147385914754,148458673540,148461098373,148458739078,148459918727,148460049800,5578376004366511059224030709281790676057631286029663757407633552628764448989084496640159319803111347726890071289854268809,44867086978116139380684467528078730,149532218763,149533660556,149533791629,150607009166,150606222735,150605960592,42269848960903835281478738002482577,42918886068220688735045050043635090,43567923175537542188611362084787603,42270086674409139736314939791775124,43568160889042846643447563874080149,164837091148735161986950438671025116566,44542112777886345611356556604085655,45110416416619516040888584421905816,44217990394058842542234905365321113,25963197756440607443559670334100890,40242836246231619887554211526120859,37159692081219635016118158491751836,4700814522360688444769508355155751734743297246963129647132183863914025658503465214242020294871513252336602297178509120925,5031294213900534324130001360286,4912451970867007620265117259167,3644646608061341711345616721312,3169281252668908119266956416417,3169281252668872081673844430242,4437086614293784211702045218211,4437010451524426632295009490340,4437086614293820249297304688037,30830500683885788332523516058834342,3723878398533908730527935632807,3723878398533872701730916668840,3723878398533908756916214699433,3723869935610413541557664486826,3763492480381300689683561190827,3723878398533908756920510715308,3644650234838872628229737813421,4417277155518394959670354580910,4912455596463784758257938601391,3941850147122770305940413683120,3307908778618033211142551573937,3307908780684086572792720856498,4674732419752592854441660257715,2753282622960706511864854681012,2733473164185317259833700914613,4991683760158784831759117456822,4991683760158820860556136420791,3248480404358026903089242707384,3248480404358026903088705836473,5031297842006212819711761978810,4991675297235325671585865274811,4991683760158820886948710454716,4991683760158820886944415487421,3565412400770423373424913290686,4555904683533645479585176229311,215350837716757361802056450171237144000,3684259481425906158219733636545,4892646137688395506226247964098,4120135278462438790265752262083,280485769175771770241790212776003835332,4120135273887592216790255015365,4734189810446059357422129976774,4595504256057592763350442841543,4120135278462438794663798773192,4437086614293820240499064182217,4437086614293820249297305212362,4437086614293820249295157204427,3644650234838908665829293299148,3644650234838908665829292250573,3307908780684086572791647114702,3307908780684086572792722691535,4555904683533591429792578016720,3248480404358026903089244673489,3248461060364195340917863093714,3248480403177309174984658392531,3248480404357900795702069695956,28559851264043388645279596993844693,41216362206317068411627154429089238,28559851265248772635984480359683543,3644649025913053013600563107288,281816538773338265745710202053815703001,29856974723799454148540266781775322,41216391921713714539212265485669851,220665883688486002845391156707193165276,30506011848043778176238358955202013,29858083935000943687647064321693150,40891873368057206489992163032307167,40891873368057206489992155247580640,181245115454917082018488752111769658049384592709089,1269232338501753784280145374108639786889889920920589794,30506011848043777960030392737830371,26611551472501989533895802172478948,26611551472501989515868194491078117,2896650335649181557428597256690425469670886,29856964820279139505146324918506984,2896563935180329289225474785376220488996329,2373932095302306522208932002361829561603563,30830976061325863755319075576911341,2308634438761110740619450533882883411809774,5457333041331187219085823743012572502344869801950609522487355899073485060312728433975269030306792318957975587050297071088,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104123,24578585761104578667632721062213758326771146633702640945569866338157856981680329147725200354217885420543829027840123991907868735816439295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8308756342123552820215523900892823516618567548334002027711741351890468257879594570776306758635402179573887390951797709943838234318985245112960677422625277081367188421928093875416138303229427432947640780581396956395172562610369295076997560399953202236253337345302512091586017834877870402393026147892710949779692845558469802138993035569887401162938217975779380015409392188946561012636034211369331932715253357481990296276108482607261239800865662669306298564886828720706335918680143286547023995068793734327512859558702300263199729685717096156964187465690139618802696411272470859280575116305340187585990203006697824321143975246644015853740568134258438241254203670066414764477192768369437843502865398717913967381527753158891507880175939228946594195570872972448208643092858033578296371668723269247747942941791766884446613958078946079768131689935230603395026362600704300536107677993555247729967955370274907486789414670457708573830073948990971755082085634482936506293365957082465892887662820448024369964456177109697978213456516092705218777248494420905459512642705073069122092903012893118588217131819256297451926362694702792570990541606057369774616793651310458111634374387674575699990518980645527531601486255961293420898354124559542185048880936397016422516781655636714151935069047255496849454997508457606422946141431467656854934052841716924443491860727426502645441986363911567860454070699233817746084368371961014126174953670619136541496289409981688042318198892707016637102235628677260202521635986324154716992646718292485168313345772388101715453094078222936728877635804260171166945753027939759625649259330360518187762077735857381852352640960118290359388951808117165220348190018591414111310950685637734799999562223881972820323518622403724056008805335353289478245421999547035369235902248275599531765838922532217881741007794992549950048738574985854487405758964008382368185271621083302260676136539146936035663560606276581355219363192638718769298348781942701198898779768575053115733789652959770611298921822894444681762206888097157351412632393191578841064932521873938461256491759811363988949150376403226792543476132630943238862211619186464130419904105337690586193289004836829766131629954350489941395951062878168328229243162985401945504509724973976953623524512502842066783634938716191421165448637313992173262961032354255222265069420432601256389651071611757500627346085756179333980020681911371327508222622951348822442113672903393075558558059114548868176961302919977588349106735579063499528419328457065539936583461826134032034410472982341992278404808983941693821282175082665154894148799109108533726075458934808166574049508629110386890880093732537300320820047803641434319900685218087850112430149585531215637903610062536100648752392355128337732923611208679708678537180716269570204184276652576914941319179230715499820496917029269493654539188290271006373300721726886003937730355405260115697777318556287760146708256178877504743202021703829240055971430888655238306713420069385107826381929045220159788527793591172515430850445987519307908987017214510703745864769277425130650309146118695900652314399197181410123698005133171235667378770823796624148403956685033780020169997508745755942757257636871001965742678684836405889391031371822384887707112297021862780488348029214128247926126800762036191746515451131768289237461550557198563779599470887894323885347931589693238947076567535061114757914763471963515451124285125518974983542821569984450706188324510615365307999283457364241127599302365021316149120862105727195335128556190097810172776250639210550036240930047132875304919299450099181929129936944629364137735127062581972802593954163040625612387381598609263957903598529855728400561568536786840398750027427123074273149367496298743385795320909763271930858538256478162940954631558858343678527374709190058453886561778237978892373268296287489895489842316627756290813344778566616064662280011063050255316935887050018677386684329975623564990411582181054391461994696972632191091249706946161325971104504087530969135835140431474548814978122461389664563744253544164)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [18912333322331181515754800965945748105815397895,163707363415856724000925370810305104239307542402570,212690516020836410021178806148493481483,40242836246231324721562065900443152,233962301564954213651421258353375974930,233962301564917944105729211220783797782,26936109651121710621469840138180120,40891873368057206489985562741315097,204715715834672574343773432228915320347,41216391921715633288841700593538590,34238985495089327422093531833013791,37159860451945310204367207345002017,1377018815630430556330556092219878704823060078260229666,233962301564951795799655930503409702438,233962301564954213651331188558778078760,4991680133381362016668612302381,751327671079381300143742187551609514912241527158019630,287035627364585074915748060390056213452912340376092873334190584515924244319904224219309639171887902655011506107176044529239299633,281815159173344405303593612030386640434,29856974740725743986881163159967291,5031294214637899650934769096253,3666789717468756055520180534594975302442822852179804280407148453795395,2562385144524194665868870409150259380798192220130986414744966057234806535565559653067897365937274839694513737470526461509,20991079307321330934409225986095905767834915023452636271239394692438289128883614811086390260999184801355002880186832654538311,7405832655303098032860191661111268814701209764465127921224,353595011675925481313622101479824365129,2373973971095984761285114265297955621312074,29856905399157254167244872430818891,30506011848043777833923005833188941,233962301564946960096377471987784619598,212690516020836418285482280756957943376,34401432955729326045929113350575698,233962301257902770029004739477326796372,337644682622688423272516633379289798229,180786690877146625427060645501893613142,36348613611995263976402144514283098,5716005690453829319751669583890992020991286702870328944601574228399708,3248480403915305045320213468766,348928272010818129802198241841128773216,25962128096456232452716146101065313,5031294213900534264751002130018,253903155380974455616898176337311635043,30830520495764334128664042811561572,253903156569399311477740446670720538213,40891843652659379770786331343197798,40242806545342526317200218160273000,40242806545342526317202417183528554,26611393006504373730557868005103211,11330096293040006539402480719477573655202961004,3248480404358008888690196354670,88431287059663199562113333663126607758584455468655,99064256112,2703965711783543760327469995635,397739251164516792961963638,245263012109722632767888566563999061626,446096283949101959950210688,4446986516095056019600655914627,26611551472501694385977413647636101,3258562849383394123482277648008,233962301535207383458027994200604153481,52093929536524157818509,43243127347496064133614159702169230,1101580559825538052688241634962387826644438898784343696,28559851264039846780347651235780242,233962301555014424824607943530302183061,289791500574969112473386972039515608726,446104400660633770826765975,2814900155290158316873581431276759979202200,343615741612568149783125404800753407641,233962301564917944400877120798183134874,615378959296248039395661469,28559851264043978941085557385893536,249905249059174629048298761330619094692,269408099157023010857464874322448136472502234062624422,337644682622696886934710375181049501351,25962128096455789640779783964759721,36347989618887069809970807240136363,40891873363220765341772897511544492,40891873368057206489989958640244399,24942005123252382112912308668402947862257533823722237619366584474123241124491089321431274282959705992860908854109482162110807087423526579,36348583901434321181318742463747765,3644650234838908665820970751671,12163225700840232273124575825084766439910154088252062308031,180786690857339584946068513695331817152,30506011845625926320801133582128834,281816538773349146078086733716388058819,329668746621658110463587248389175547590,22717804237470210811408947867817671,107069113233770075964654000251119853755270839671903934306424523,354244615769565360657607717522465986253,107069113233770075964654000251119853755270839671919328006084302,36348613544293647100473243922863824,3723877189608053087101741962962,4437078158896686718790319642325,353584464743682867896637870471059150551,3723878398533908730527935534809,27098388727737259745465289083918043,353584951580955029456525739244800513757,353584951561122601090581810463697344223,186104252313394660267135303733100156641,186104251956814728986137381747525162722,12163153803728328577565910284213938512085850501961129137893,40242836246231619959664587495085798,22717804197571231167230731606038248,573829897749107476168152875385223600432531402217178912003440413075442585266536279041073819213830973094052493632050921,3288119872614595078127415236334,350936555684355638941192705867319154416,40242836260739172552926703639762673,29856974740725743986942745207379698,41216391921714895004714603023603443,4437086614293820233901189404404,354245183993957794326849152608494524150,180789044280397931634582743388680099576,186104251976621769467129513556234737402,40242836246230733993472114470328059,4555904683533627465186666747645,1341088528850547207576482719799430839476078809672062720,212690516010925636152086164764332398337,20991059103942202372551903647126049612209223526713908938612974336051665340390338945598322203199704474326816603551353675028227,354245183993957793293813470082250151685,186104252075673897719044521743305938694,180786691055417244786286724494137726734,9266303372396970550954319531075109052161963208763375953238171671085663280758285542339054117390295995995232031,41468604950067456087844,233962301564917944991317048532981880614,455767690506018993347860265,2703702151933648721566110947114,170161630516349590461506159492251129646,34401432955729326045929121403639601,26611551472500956462171267321206578,10691527065739337668168565762784534715551985237901076338484,65688699906444260545565354198087374966429657367215359229240615173101146607045574154572951331000701488058819778359,4242402669350644960305875215749101594579006612058608342842,1551823062778045131163038410943566681403433289952872295862933015714737523391212177748930260683957475954918738262194086002756088697988365435377470,523346077309943452685067275791050383165622362013556145882460855710103931662916298524479450353756971343778936883615552,24895634994610984464632109969219606657205699265310922235828676486225149584343947563398590887342073228334966239810428433141195835359467334,25962752021862366931282220647487317,29856964820279730161315023364265815,233962301555033768375573541551139198811,4437082995780556760637812774818,312791456391284432074672837378029627084492551882692560811742003048775693740309915828241329658927747077881338834032607,233962301564917944548451073376585029600,204715715923878001794891252588375316449,253903156490171148372711856178913318882,204715715834672573900997489475398572003,29857420400348812579478538015905764,30506011848043777960030392468412389,233962301564954213651421278145392121837,312791456391264274371993237140134610103967435884189466002266891202961593838401241701400708210419319180441894369990641,173312846961858250054585257655987200737064877989996013264882766326492315245212877706447205338590384708334689382265281212391200767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1768613294579706591250355647275530678209249110579023985270596622421491373170610220393102046984876283846095292340304380265236857274324723842429684129676527876824075117009757692938360617636889145007525701637210666710901621233529488298403324999297887653830806470786168577578388781316206232849978631512326158009058874725757514852368669831392190168225128090798404453403605277051731845493817868013223240869259332207294180249721053819407928698756954480778752503217492946944948041423540745340025824822338750630972718546012414486458858787712573558428660573822452625088773008882233152349236245471269509969330865474349946940944076811775200170079259516690858804340272904302327564059189970746539242506198917901703403837727206742471053553273264228633011812000265888443443101586157296741432106472673666272620193220309205457417650434767379015662882311997999805592385114020621386652508146795699106777449144414197945997748332776320827456983974114178930120388553611735112656630837347287468719709821742278933792190393897149727273937673622126927853809124365846721255606424702161196364502030250934272501351059611166041718902640669476872452053545426131236829683367797607415192057265161744408669721593602351196447730284272006922395844388472644294435925641966211019227324621340760924566040012369361661349288086730855723896042655020923978091355323004196428096961880750019901096999213548089705277178376137276487104462863850982109314465401296659052941475580848942411750652123853512547442253556897115875240038330819164638410741637454729802144912031812821949141623537579725730380329523428603664742977901529603737943536760245659957000379351049847324822621598128937694378646910268608726055631252012767593441422693696331197602150702673714017689006895554621498890754118318549942083053448979530605987499024459505521294651988183734855536310858574454948157796309934866324677837116719959693295991887385822289616385819950945817232308578280648677482588912307605865637374942763066147661007976853587625729417436330847559134929685920877888038157455071718675224093509060515612247872471759272022251355308662360514538629765627720637568929802334574358620843761483413856592492965759598885289582490663817981943368917957231229192731538327364382965316650961284807692953475519146154197129635375900867754184059919802976300538634383254363486020346163225176319865021804518724244175593585189113882957498697561578740928796318586338582027112638253957364358351943281999612362755752573325871454124218330181481795353764125297998284494776347551990748203320529063053428089669317767114455830710793801220870865612947767806978636904812205814944801714815317137858763790006281362282790079134475091378796975450931043364501193822790970340587943867978669180132301199072195447498153750585254480277789138936757994354628707191326905929924589092925712420851016168295746410248509382435517188615225270664040688606957344034581055747530550358444541702601894347097968649924652865667166175051190449224596520198295941428222806942196412315297013985235507121691646621632684856060839575261329796092173335360156578593994484429911054708447200317621123459993701242862488640726575907192797543477658248694704887630627141724230848936421627410834549897241987519466530065124643950786705291568819221827236611570133741147406321118336076323992155995062111872836673381736306501977686058469964211584575359322615466499094467763589650393525880743234155268579040920204877396928463634586823797910107520114217583260000331649252948958849257329978)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [22068687851210498055109441380161556,1137511577891686624730932940520992638815472457087588373,40891873363218994166102640828258334,186104251976621769467129513556235032607,40891873363218994148088242318776352,233962301564954213651187057966533351457,181246186805370930926867942350519935138283427993637,3723877189607710771739761481785,233962301564951795799655915099240568890,180786691055409991231495137509729638459,36348613544294975410161736666748989,2901971893276794588750624522022908462209086,28559851261621995177147189905332288,26286993318060046896767398479763521,28559851377683448706738262462961730,180786690877146625427060645504041392195,233962301564954213651349200745378912376,4991683760158820860555331115138,233962301564954217193286192484198160519,2069082299643563028440709961457790699313306,29856974723800044570442618959861915,8043350799936638727592340128559071832689072716861935982749,281815889647099267244372945263656179870,1408686131861999970442133991251386387738585117037668209902577744858421205856669420094418551154856383149982153060433151275544302688415,4912451970867007552095396337825,212690516010915964745421159140854601890,568963797081644048095083763907171270306799266755374233723879779203771776591175315577014943401187387480231,351586728002387962581041538487933835433,41979636580850329333271434849011679970324667658900961155628616752283693832376889992246611068545581976687274680427259862554795,2814859608156330734713433710568200143476908,180786691055414826935007816193742739629,218001829662727834746766376423557011630,5397724465529006885500142131378,26936109651121710621469832621758645,186104251986504738041974677508349728950,233962301564954213651421278147269630135,343610791803286033674377261040223230137,186104251956814728838563429157848750266,24309178997251255822705718412284461816783935677,22068687892318255800852101250422975,2967421101444536439310473484624526974523591,4536115777825355249546074101960,54455112777958980425929,32291636405231357677767748917237963,36672854840491326993900825301063884,26936753379942138965160789619939534,3644649025912980896623501023439,25963197755239945819331059543709904,4437010451524300507314308258001,4437086614293658086721343985874,4912451969686361943163406817491,36672854840491326993900826643241172,5159836853209985630387390552277,3644649025913052998207131883734,5239044458524485725745940961495,5318301638800411886760642353368,5159845313771883211573554452697,5437269626206829298261298419930,5159816296010221388152397011163,5318272621038750063339484911836,28559851265248772473837299709253853,28559851227771334232054041976772830,4991680133381109777699910097119,28559851261621995051026607250610400,28559851265248772509870494774728929,29856974740725743968868964479965410,28559851264042208053658877703493859,3723877189607998975727633209572,3723874771756197669658719721701,3723877189607836898917606004966,3723877190198438934259764467943,29856964820279730161315023095765224,20121338862908348230984206725355753,30506011848043777959997407119579370,204715715923878000761675388690687989995,22068687872975737888951016173574380,163707095806951563424863613256323665909027014187245,1484759985806680734566151157740958848232116842340292846,2562385144524194625555652300674566603052831853718132201843495160418367281340274740034023327453601045758046676897300060399,3039017943678098689530286861477002765772180086097463963762915709904665810282601777793718690379748974218894610212803368714542795299056,3061200655156341463227179279109068066360442566900994431647142866587102821772155026902301714833310035063225104793024497269826146900209,3000315644666086263138759895289765420748426910492562385016546347556658443053814603064495394263417996388161410267167193324985969121522,904032306555553959089378864881746533872071292051986676,35038528731028451527801276903083033868763713424816024576927561586416362078982397655870301915514368799102613343095873414994165,447606166683197760683615782468577704922341420401486074406953392375,22342708099565453941660230187277626966688967790334975346315609527747438242948569995512,48552154674371923908858,8018640125298371648628583276133706431745473437466405932763843512845194726519997794589157047664404191531604219,7798464258163324783513944470184706085429003198506250944885034984264050130415503253014435266565832125622360316,55635704398676391729405,330041766593454182076881150,26773830569670458128924066040617215,371664838839357824815993140167041502360449717990689806306155261354739766635804112127896967951018321154123500754156863170969442560,23123965602786021398947214341419333403336218103176778750411036762402514882501355398504669081155241535512759876192928879951498430120040705,13069576964273974769410437655799813804353867091960876079362,13069576964273974769410437655799813804353867107354575739139,26611363294734209913816903898601734,212690516010896621932307325074059073799,388070205934956382462777610,25962128096456084878763556424653067,433460250674418546982389463536960406321280858205387901124459971447667760566863410127503652962470122404275775107864845,27098557094836009810795287969995024,26611551472500956498200064340236561,29856905399157844589200000361732372,354245021734680964080414049705878722877,5279133646005376947520297605440,69296061313584868383648415662387168508840585417439323171527488451137224385649233290942712732514270711816311118154,28559851264043388645262002928752972,38182550829008197860110573261796334359067378618542016855009250003184306600583513823647775353066302622955150088541,186104251986503528821133269484504783207,186104252313359593744520944820638882166,312081715930307235946571294478026563313716248612937746209939323203102199587223351845902691779096915230260813512786443331229030911]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1653159682395510742933429324833535087975272978753934778369278619359744023618390311674733742619754129281886640925786066247608088051003118057714159014717783886259846173662963760866634784064608680094727822768915840666683285021591690325273292576981922719117628232405006365252261733033059568147883998450660599447190262008435037613848335777833965828568543916628525980645773063783239451988568549457774057746997473437268803102144578456670147542937073129538916148852780544806632638346342717263270314718667722341434005897738797527523925979360046526081576015734757461340776597391028230884295317263075691498162773628929402694343564838144869064401922250340732230090721020890285595404322604652844400786683519692736732812104522805907065599685580750297768977071466846460915034000948147900353971377744285656764778887486041850389443563968380991612354382559898245962394989828024562229047029238940886176487694577269387374281695988962324943275189556974077674786428510804046000126667326796777706744248298517877410874926318133649555468163503949566842099633415952554100675427570127754721204604262081274514646032041373424272153821305484995934045139944006608873496568366052806659529158902304734723982870695113430643501251690983050368834720760324944970000413886215607250046799197361286057203162358963988055301294204119570874076352721044583167519438810611898211915464491513314975769356408745411562799302182796856526870021294056010420668221720562487490115087704040288407860769155989327198881080691635419406078380223059317252095412562564814149461870099932031520283791751360596090676825086461458396465028326240596220814746696434389433775323987092966670917594125357299107106596690437782724141088980380637719995448121944162992918056021702919078192284675525800343942004263454230195770526234720892611838090248093773029440910846380561013097757605082562799504293371942711870511091594464403009352659452907557962725901683616332572757276161260256931182050232656121232841912475722256002835419313013007015991749011119339239558034986664402116171318230392197443346238945631678475385632718142010571832623816979744181015791950327771243602115448714539817407865031104784183938677285546696579444493784794592895057056974242450791253131027603154248447192016935032023110478338096267261633017414156392244771912636415184990420071240786345449280825015063361466899049128735026056957058490961034177049645261849150533050739435840838967845279729334700734656245147055270742397569591646909524764851875080022085358146566927994203298657533943830669614910781176752630107800420876663211886342657843328447521457564907627840441385659622120932964413130225535905835261743570498636897601585506394115058277247363487668330852838807787214426705641319715967869437957185639872729602356636741475061299376450116719433825656296916197287492100775623663106651505139394102331394121152164548169316321999630220305068436014792513649661905554945884239367177122286031932790412009087021707886685933682381639108993953862183067635915837401811729859447255955545534146064643653913193573064312495117862385471793812352178639688429508109622329184593095322255387141406194102249740726237647743298406133671897655680382995004325210080126701551802050172974387717529460762414097964503163323089803023354982788808455464388265985638995335409369480075820839106599789573857505609127486306307985201588310842269599436678759604)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [838184349303914515473806082220227423812028689044085267,23670242534646525726671141153784369164349481476332352806237884298914080679815981823083554524328500563432334119147369618137050437323430474,26611551490636024402067829469485645,94766668367,3495972896744041673226151107152,244591987919674398055284643804702349916,1032591779732478683942609971683557998581349354302880579109724826456164233176377125431481560648892358433384,2703749302401941072917420939883,41979636580850329333320710053925838083168611997217858152026070099096106165832286274269833199842298878978823199640339257334380,15745153757304405338360521699106585456322648689,22554891247294107745196891917359740,9991675835614252638611677436961386096025934465,43567457716127399983701145887611522,312081715930307239253539503053523762954746773316865716169607214625367019256494614573403102395130967525071535701322573760421796485,40242806545342526425350395924060806,38182514079275647620456727862474545375148923926629459254112500317077162241892271606321019422341388908441488169607,2896563935017990779398043879188531699063432,186104252313359596696414343177611483787,186104251986504738042100789293032381068,4660951429520950776456411530160764818334436553565861180795821867920783590017211713328102881807517288803441293,4660955911744498538043597550510953739120019503548317438711407213431198775613395322649213547591895303296490126,38182514110632894597139450551776722136481734531176932352449458405841193361991701039737008909852393696879186123407,38013280590585171449986091359130951265525254607873514762143689682026982462439043334979659391475090312765062618591373820009104,4595504256057592754539315239569,4660951425692827952360867083145107215828966218366096844452652791720958999713808389715463098012716385177803410,38013280590585171449986091358930702480907669287648981477190294171282978913468107137797124240741757213473127567026721124358803,4660951428427058415685415454214214327062354676874951127283921068111654906611257436262692340127007830031047316,4660951428427258664470033039534438860347308072385695130832892004308837441761990769361984275178572482726697621,5124464893285100517030539279817521365324115174750205123225520209537322831719396408020481267333311300398438298933555993238,20991079307321330934409220791241898549799185102763606835293521317922287327962172079753422928102487669261083332687708200999575,4529336991694758303008276658063465312256805560326871273852313496092236801327751406874134422117346925018965322172486228632,40988052627664655637924277101400743622048448111986266020798217733799180936614599819805203950924704387801303778343993456302746,3039017943678098689530286861476999484595711583027909985398719493200210879145081155594972436251318246316895022484322076416546409912987,45037000258981562813850191506578637846322978385975591073353538472816892690509404326262221906368601598161650089881116877101724,2069082299643335183399969983785124686076573,433460250674418546981655181324724876574189201762033946477202937193436195891796574540407373909001117047328723831986846,13069576964274287034289060568319288050555597470766064573087,337644682622688423272246417401647569568,12533438077971378875272421178090791512704129700,1682984308894766867571427560072759556001022744332707547204055512806739316149520780276937142700672944271333271851210155392335060171537428999412389,233962301564951799341646958827802237609,1219655089612135955933310786555226047945390,455006387322800499140527227770466373234713213219740338,2052702877929124645903210152585007542147771,281815159004974887521045105129060309693,180786691213895330036846605238414875327,23775104400082959822357545470769697997927324354,371650791369730738567002989088943488854795477236341618950744369329449856908095029713644740227192158996711516983801883864481241795,23775104400085637417334250770864165521748761285,29939055117091702234090403130809033,30830500683885788332490530710002378,26936278024267008336379222115621579,1595471651057511637145781069908116348316134054427728588,5031294213456947671858020260557,3169272794910591327533938547407,23772953751053621851310127175548314424260532955,2510212529828287437203717647563373099490025,99752125782009489842670684273282452564096319593201,12176773166748799644962375064497673980281461519,2814859607345034342104000622520375800077079,250577651512265662062646789011768613659,758628627412244593017028238129739690066657587446746624967863966507,20943449429898952881749213855203814256183005833789024599710965719641519399864492680378805536530785024094866338615367596932134847916383103,194765655289041067391732647235656595906516509367170,43165533312987667195740537331227531,20563034858994026530341131484477709461491915694,758628627412244593017028238141706474051539040972047156294462741433,8458991859568465378857860888031707124378413918677524057816652312952259181490551816766941165516650153834028004,9991430827656229956061603597071771773694254053,233962301564954213651421284744609405926,26773998929515800940641452321512423,2836646320513669412425570823782266377968616,24578585761104578667632721062213758326771146625552507443744268436245285367883502809961966296937111444186534597618076031665785817849240553,81850515002130441541042820830093062765262405901293,33752148195119669453769498103225326,20562506766018331458906685094381359209619692530,2278317585835161448223618725335633232540621466687390269054561586605877554238727068191312649314448976362610872796846554461838230014817016587596506617736374215937784853731574317959977983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 119862717314611511670599138556231714589522206262056979630799600843963172651178865554731282254108813930775734359941006435873235562119582711659778255899106888596869027193211501533332512915354023027501996943034296537448010802369221088049435592423794713275443433927709746396617320120384138845731275396315360161583280179179269105902913115847179873540906672434090681367190126457901054705349678702975901354382003109629193888520454922816105662982880677108164877128657185133174077672392539714573786818575522218065670379140766422357264963961619328770693152689077824851008845422148356470009244648613005212715539721697351843554408920585291999768104484275026963664427366311944393513620710194501503149004382388291589042496607548162752444656810888612604605654126834898235285919816534639921192222530118511576137089959470772857038173526100403711325227995646546846022824317198051456021355257720018951304365541940545586159508180206294169956732097511296941334090353709579064368652140373973614874893113535646959065135760469489268382706828706207387487862924542155758756351932202995307016222327214195709045340303560481476872810195431216219216100948750858450678765395993823026871210846593025491549063337646348077219156959897487846716893540520315728240943140530954825868746410659113643038292127438996157837288307420080560125065594278503697154607526829830737102303084423793008736752968019247491323402300107437311650477269763477977137557834142034831961634365043465595061791142123799074182332202675781614890658532049389567115915819665850950038118537721753851176878604402886247402972776414170122738480930719867095990322941670000460724055211911470584461537305346968208169729330226934394685494493478749053124722827993530282521613550927290997193202709078051804047384459729251368781831279457704628549202861663187463223823787473392483929011794368067670652878522279515711797491028357503491800603283580055398440042188628626243958083360613054335634595391552782441909177502393853848617608389690272307990540961880277483074545318223206746857353994833705895970574034294808613720189505291426775330914322654699753383297291958071360188551972629691930645561502162680013999913135827287807661892143836102778211327775822900884740660476939065222928446336228798336092481989487052113160664092929020699324694942218454441032037538784183092564516284054022912929641987422665079394796012676031217344779854516733939477524953303757292484082882228534562252144773337628267138331200381450133187937118771938419834010127928397862992866864453376558097697899381745464204526839022709988154684179938066007350695761985134418793408546824812079974554063900752346794482466564377376416441063263270146181894031761421332946388306662936509926969878284460764057502456165498237284002577886753130039967056596685926295227140334665202036685449334746503252782646445817349408885434119485810514911483544520739528801843143544270298382877440248836018218394211492658634499382461290567246847335450977910061145159066227271144459159737489148998220492996465338683970998050527492461087735932186791863397048903145285107157807622280406628687058728374280855796912582474151811837682761554451015786820600728224715704690179860028198112)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42594090240179210680047847661018157,29856905399157844463046434237226113,1032591779732478683942609971683557998581349354302880579114109331368156941930988179929630409707860156062857,12176773166749205293149606638955310836053286026,567673334280898441343812350645461084371776793883761840481358208241443461559084474594481039501728570091605826692291733,40891873363218994112033057020746902,11304384577840473438647858905114739006753800665222718004395,107073551403733147644507772937978818886555627049643743945792689,40891873363220765539926882532465843,233962301555014423791446169010584722647,567673334280927558025460662100198209674962979615405526094165980313254905065171514418390743910826620147086264511864057,1921986594551649649267268345641602916654380,335774127125828860188494632453752255651069223796638443231426003604717227179253819985861714203135879436148602383940276540600851758,356909400496916180094762251680888397103,1032591779732478683942609971683557998581349354302880579106070983061850871670990969250287028882675370925567]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1364816187592886745824674823245125795709686094597787387773715482274235533938927900062949272654111864910667606645198417732977832523083708687804285479040177884330512399024711829705974616940045100653960262484304966317426858733122016696282790693718400694449654776323452450382441523712100015443191014869555508370316755044984785658345942542954494319873269696194175422765009413258812090106938347290549638931328307170103660435521151554326565591722197352157461795192052464532940221689589567837912831798702921693984913207498204117210246640783371702420255927211114187292249309770613367983866460041337339965781125334841972471773995562413685224279272626257913964812201446747650536500774467583995346600881380051442366636262815923983063215179954453848703280554539588573350050632208808077513665362242323061521557061252571480749889680339967549606019924756268303073871490377692905845485767563004883674682315433448011900880679924656051927617801414004319600980987183464248723637754788213814394169283722189642187436341587586753566422984760496797956059266583175636118135142701563297518742622439317169170333994559235220605139028068629072819848653110573562505381367864042050637038998358749309116578224518237058161592881155852435941732204550195690737581644886279837322089963860828537326588176095843079239129863665784578491779916144342621795085914065826648180296143954102213994334135134319593906728582438725262768146611789595715209292024422251154280594320733163003795585457074545520900608420233759761556653873471169077088643120951386245660268747647225849187974768780140190862297072418279878261878027789647173651013942268114029091695304607098179387678504146337175847339107608628144254304685797831595610551289855476792936944347150731321158596795054733537578430802725253503265501487945327655326694455486336465840967742538887064145185752824862980896873425021625117583854363984789531642717929014552566133991639811921561591909039011609514556876950206177007260658288465188939720625261295389662006285886485458295299769674990654639586588047102542154303292834557437710965460334373510200837835885962195448261180131666024252239571525997576592010834841492283775258213256225703189325771489095606582678609318384572243796790751624922774800011369246685377352380119997514697980754649743287414574818538629603031409201359763566120190607516928097369120960647144542550241308027916715032926611422352914063285004307783519888709165153004916834741399490820376721116600605157596805024935617903992195250983023847979857917305399670258297281566189298165379951775667142315414699302281119008708804773958783848003213447729586654090425027808035855048931562356943553666878190885499128789097435286858501496497836380537499983899033498547626419298835126424244571446910246265917766718843178148006426775114543120531930580751545308708701898033302951577540092)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5003421929949126512399553636844518346299984332198198238266502362508535408011908753315927004652229533218440154627002441218,212690516010915964745403122748622675546,40242766921588977184368063338159707,25962742118342052648240021454495325,1921983935365441814893565672358310819503726,186104251986525289929022537142123077231,16815589504900396403865275542078612630493306486,73348596419527750458999,2562385145877010250961147246616475391985337427344653276383953748649466351140950031279791191461434028567927152530717515384,2562385145877010250961147046367690774400017202811368322988443004645917380204752848744640458128334736632875587878021865081,88431287059663199562053905286800548102070016777850,612000591251831030913496127455607818197015776952284026040253449969700747235607909308492194674710093681524178392555133,20991059103942202611073519965584948894859920903761106762857742219848183408818325393851134322461477534117200416494747654397569,16815752882973031264018844044219092818731310729,40288013329350044786314,4287253528399804622680510329774227045498810612072933027397269744741738437860245664579595047709791691870947935168982261392,30506011848043778176170189234282130,44715231907040337174163,30506011848044368562052540487343764,621851092800929650716565887480643721648285711769900387707240523320762177678482211961345761238431322591725835390131862,190364379786527528689797573576860951731489330011799,11330145295695090796410666288185233365271649946,18824324433768419273541641257098907,42269215117471162128203851665415836,446104105512724192085253789,140912772393618850964347039483116953248,2052724147767557444167490197129870675386030,134831242885678234715287371766528706132179909975732,10691527065739337668168565762784533509282550813081605512886,850780496270947030184693009000118460968403774504092543313112047289,244591987909763624186083913830461120186,20991059103942202611073519965384700110242335583536573477904346709104179859847389196668599171241366604337625274755360927882941,3248480404210434936088977514175,289791500822561956476607513468725763780,41979616405791543288730266356900558281643099909098612526655995427523564542081767956462006836308153146681934029160584482758342,29938094473203659080596152629403337,47371563053654512606922,348932653486757012514218377358037032652,135573839565,388068877769407265973051087,3179125528681243526021012102864,960902258222614629489396856794640301671396597836127954,117293223237729331958773604885836222712803345145558,8238815992433418513743222082082706778061943676426560920642652041426339322624492336163878828762976257440849626,180786690877116401986188172019386982108,2703769857682865580741826780894,426754503997075399563648735,42269452840646544884311788559408864,15745153735371900048732533245992720180065705702,40988032452606170390313592939148467906427895816842927856849219752084199827201663126692222609533632274335325423226124201205481,2703893177414832305747809312492,34887487749443295939819124416782061,3307929332865723853856846683886,3763488853013203693685460868848,25963197755236404044468907309571825,250574081778457597195904783995239505650,3248457433439234608620227501811,52912628256154607785846579751553329659935205293215388575739492704563165338257745921719789831848231794909045169908,28559851261625537006028333647437557,1219686991570862150468904830243320515010295,2069082299643335183399969785582756052770556,138856393785606277432975212465941412166211096682237,1484768762309636777781486467820033495605395628194275070,181448059778648693757498328056246411007,181448059778641439907432735099429428992,344573938888103088720846389851262173073721436542707465432886419923770122633361787515061544081096120120088793315850189847339835137,14604483842678171126063670352781060,28559851264043388645262002928754438,348930787247542048227791371861170953995,15746111981151217004351306873393275298763611917,102317425452138002376975518778592140233540389445390,128990008739388567986989593830309982194564688092943,40242806535669791162333527121764112,426761587546799704031469330,204715715834671364975213941032007900947,29937599234316129165530361137045268,12533438077971378964404104006638171305441074966,26611719850481367213785215750381335,980554908393378670689491459868,41216391921713714413041105025015582,3496198979155406643385023733540,4446975634582358083198315798310,20446570511142031293219598322638632,26936278010966315509361283783073580,212690516010925636151960039780141014831,28559851264043388645261990043361072,186104251986525289929022521747618111282,30921872737681517312216408271469517117265674722441001374629289798364405557,28559851265248772635991076624146231,167494411364963138822931796716463628088,11196291815866810011968004041531986138970038073,233962301555014424824607952337401552704,4912451969686253803995791793985,11106778465648202189361466863599041338678222703,40242836260739172444785331632643989,38182514079275646585744299207220317269934251460885307607252488446165468484816646180117314123057609533719843020751,244591987909753951451235322700409380816,30411136949499266549467922755423908813094663167258917155898026927310381251298940877736335164473380268316734996869275904483327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 59982515153659485127912244850604827849550136658771623679974552751502737604400665704781031095630563012756003752412692340664140382568801561035226217757091603020628541532092947509768971788382265786738559681356362687624606478496332307829280611797899197457749766154548713280913103136145543605471044696459953818790730681681885988750757753972670310100224275234145702071412546513730033483475999383253459298911016581731125803491507466968862408064625078695100510701521141996991333774675883320943809740370152909961396679740854611517527370812681716072135924576537463997457853932497361781146267738018827013326322768907885127618510026327858882261194877470266925919774667877963940500330437369989593499771407502869770630243425541466264713572098115919317495287419027674921099351716806433430229409879624235488019926182971969166434474375059170986415148213427540557172579033900573987976619081802446014574092412429571589193720739412250030312148891282383060901154190254656284140449468813659582241773078706282911199277196794537878075382854792947843312905284075807034733511950667963205437353198460865446141596231732413625671259388273059120475125824844491223843991424657850308354976374862985103593970258900817823436138878475333996568646891266549822513703093717792213130743574720886788990713288444678690508245684170350276047393474589277623872507402076354774291620731994729806764729828270713575263719503108164855841495229151804773022378697052486931740618297793205215226926646926352652562600305427884903935778859584908267264753969518462803053410392014736999902786238175392407488724895244128411937459124016446581861865842672101260360657504542559219642856838239706674313385068420884944059522130776030073868377943674515370511417268457840840622376204731782575942566887097726079675653581641949072275232566534068485434580185780448427149910566594192781166612447630647798801714237791424437019625466657614144288243921815366536613316794732950782397218058050217824289474815432661979894731520714801681539978145188463965050425189451645458667496750729736061943308771454860930893333463024956640674156380457985142403325901674251428487955918075315994774881025932027147263325617369836567922371769720570574999058339069012107708233901284618734786129022848560542369496333558344941269696556010462502596924920166385716652989783533373701148192952978488795758711540732923509357594198927090123909755264245465152912189642511625930123392966213039124443461152687001825909384413174112914342837526047221102534950331332970953230950307514074297918152165297817336084349931825605921722411205159702676714112978775494823968312362707981182249318902827694755659354758476887457598350750861566715310938962937576885648317334903303302585091013352063128715949126754566769462697696162408497906642448231694159263443337729506122511576322844062804233593236423572554668229636413152680576477001183573661809109542999025244637009695537654129459192020401890684787801384721180385798948780225035255858691834302309609607020783062307172938328492536791772340877217288748751813407752429753183823631164615527988673242386726559777533978685869825184621694166652926340660978550372150101322893057753340700949234997174338110409205524148699141504916690037186556971992186495739187879797864670839703335312497285340302032072200015162215372093743225456194746)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951425692827952361364649318886385490020930283851026275938531026058161989823002692258833570362226274050176,289791906777763158809924318839562707074,24941062413523633851112560286209236928243490425753175337931292905553987333307625126290979182631633922237131063700174189947645840878313606,36348613611995264138558119378985096,3248636355788757190252242935945,278644593320595867425281739901218278747926050733860478624069801983688388485259,25513157709174282682218376104739414928141933905928956340707473,26611719848063515574542745813033107,290370052970161854091564477485846026588871671232438421,28559851264043978941098753941577879,171958756330810543266843704762564264551815568308288403193541451739615691587900692675562368243982751378804785423668655274154107032,12163225700840544527145403180251292755143472531969605378261,22068687848796336359231651895091414,186104252075673900227801761947293622487,92082721565096455351202076722645306512232304648417,26611551471292030678585439728967906,233962301564954213651349200759338049763,353584464723875827563219691251489120484,244591987919674398055284683396248674534,30921872737681517483879854822070529824324481022484722605762145268655038695,233962301564954213651421275933482197224,29856964820278106541585164924264681,22068687892321207279888501615796459,29856964820278696837386727805329652,92082319993780564867208056281399327912540359926005,180786691055417248476049887996368330998,2608810269265688781118967317744457423132746733817864549264316566679858344934613443,38182532481019269939379571675356371921883166550538888235554153538935091444367357908928349519181543286677824446965,1292694288860448750739224082690291722092197800995672200700410824564774286745053491092930726589866836934944343306503797953303390012186141533512191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2372920059834369197099474489130696562913917274691994748562700023982474465996776344735398112588741063525216279099149225114480143064436495022765382327693139697031371249087058329646616052006551575867807234455006433614485629686450235180919418546592414646604469172486795069612107113640315866158498515243480714164857468856259590883171090765067831198244960097963371624906900270662360366263089245227049103451657793411348225528735870720092437369087000715216891300601511367263044243786905595010362763013769636341223247053390520576890480731573448472756096966897338309368461621011894418728643878970527808797364649120761628736300467087994879912425448138907300711614225910318422759052140564686937383695020843606803767317859454368564282314410015192055256417689120053303718452287721107603880211524521658663157364794320376918893814524162563013361736512518138999652959867407736441618464631371002174368142948676186527213667390922042494732037778121144177087806779666547025300774439815044237895787739551535968918291709440999189163864261296796129844276161563082580158921402360458687222882849180441359932036373934520285490551876508553851650106120977180038770323060375795124125309767303084696714460455713964127206689616489501265759033689210822983910211218604462701757565789065219400195111504699962035683161458770410183133487960214310049355434190290073166806315152616100388116621191555467557346925575323096825752332714804315011394550760423153982501909937669652972331919490028330462707475606875218244593603780070550510358174051408778766121550350420954176660912773226306641590717272969690340559550463768647388655314315138010309286186395946361686602633058655010502329190712861671352208129109915353621379270008539102357112286302165031457914208800561474984263319746230223317652389476286581041123415071338012280642988807595387104931789471128493447816361624085083652115890196168280029771411439720603750985819216262431762857383620142892912386776902460540726953180666975330031537939137109872060224665573871953755097718549745688081656387723954993992581722949896066969911053266795457619498843408097230908614058301470993200561554808344141333374747320032889604500740962166879847601701731911421030960141484193521362929445542762330664607563384476131009119068319441068994003140793312613264360567240406450270097717267158087112052264131494379520169940693054003469406012402812744446213817276198260665006315247941464258265778839300826135390683956586616243316493428220217730088322232315121171028018561131567814173490753989718467730703029484459593859778275497331707424787943173454867881331716368210156950821284197406733102212878522099833275319934993821740173173152999920828642587889674798558155512785935736592339540383551009134447614002232866219200029952850476742526054159325319916562371982075708178888466144690032360372721329582738877249833272583724920332824537696822175369045680863634002835253969694616540344950312328769152330182954984)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [568964071288992016604238326480333253604827398082950405080588585098355050048693444211113728487521041621518,1486422505706690100470352123051400514085392,184168653947468969907482902356989914389424039928339,233962301564954213651421278145123623444,204715715834672573900997509266607874582,3723877190198438901274415637015,30506011840787566422932642013618713,40891873368057206489989964009054747,233962301555048275485372872900047577628,40988032450142041770642862839132466042844811047059363881061467073779903612114849466256870381604469114063790528563349999952413,38633489352893529549342421272000640196967901921024944367489387180824481567825491798588174492726065412569634546212,233962301555014424824607952324516160038,40242806545342526425341584798556711,4660951425692827997183616523629003033364788283401682321476231598972595981308866366225600236907928797357122093,186104251956814728986173395150039130670,252563623901301425181817647341434741296,5124464892984450321182427871365737105003579696887542294444934808707328399787440558454229315583415128583612592304070697521,40242806535669791144319127806845490,4660951429520950776456411530160764818334436553565861180798823792373162248720839798495496261463134959936053813,40988032450143244389601782773312845951791112500930532282329314747153134655792610167915152407337266303143018008134225955496503,233962301535207383162880075824964313656,3169263123504034410500541162041,38633489352895716800067204283925012699195019542390297536920280393260907338431901751587373868649288925746657600058,233962301555014424824553915727936791100,289791906470754029510015992413751484989,28559851264039846654222670534550080,180786691213895334169277583313072431682,134831242885678234066250264449675252565867868824135,517868495836880282234683017680351981337613053550764628,4660951428426991653847438945432730547630630534081985979707525025391525046985721439303891116038533070995956309,34238985495089327422093532638323286,38182514128555773948878139951946593017066744265843229704195289077726152847684810882804163439231964051836529386075,8238815992433518654454201327282050421890104248353566765362879340370251235460799504887640153805020005857862243,8238815992433418513743222507071182392376082898433621935747009328737367956219706156960732613989031587222758131,8238815992433418513743222082082706778061943671489042740749898116895832490352476865762438141053809509951185752,3644649025912854795834472440666,29857420399139886651762124353086299,1366734840804053956537292051786639048024924,28559851264039846546127481236923229,28559851264043978941092154455794526,28559851264042208053661078337364831,20991059122413396394878381929023958075172798865751529006689762959674778686623253088916297733624766974353116661242146121163616,45615424234137910638041124581819149104729916585902638894932961086553103677396293002633108598444310324915007140231133494616932,181246186805370930926867942350519935085506869863269,34014232583082358616608751840467900200392389016911309017167114818950374246,552897581957272911820893326768018488631718657433126273784695645276922669960223005449678770883490504848623963996267371,41216391921714895419078755432702830,1344008603278349564769283295119319891658772139160478586,1921986594145951935965295767297415696196480,4991683760158784831758849024897,281816538773349146078086672142931600258,36429713539848189993225188093338501,36429673882246341224712476596773767,4991683760158766779976407327630,552897581957270669341887355661090927324039488159829024266162795619023370371074794134443555675160271739264702410236816,1344055738847242794863077267926359146864705637938471827,4529336991694758253733071977643011521322562466314682085712364569273702776885287124646871215270685474597008206167495779222,8238815992434119396732487611096780055589824856514632199436876972813339482518073578345235527877115739021353880,8239073563899788990402639981206967552466255599061023089287316210029947802662217478299922188249064800692315060,552897581957239312094243181068721829247517173513305804307479634578219105271974424685470420608138801977500582537176034,356911753721899284794337178875825759203,8656052683305351138320022340064064946265499619441110000613,233962301564954213651187057964654044134,1368944578654118810800524198042380044560031909921667011440160180925430184930638342674320493420579530306150208952191297971235159154598856846582783]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5435044966565602516402803282223014504128130490424115931326547493953594853899594894659663633431211124167383309980760161989961843599764548728858898129875727664237396452586017625101278154649631421040524523251784970676072224795712096322988335662378534043070186137199638664495598753143036076727463684847287396077582169342863581301264747945602585755534522781368386383862200822633611095960774497670263707109484009335400341287132034932085065727091593631718738245155363611669809396886372827572344833653808222565461131466771088193581465073047648785021935441023237166491990120274146227621949821131584620241688860470785850027754901486828056929457126647185701778049846116776716648337426975560892201689199619521100504124610560145347539007665841336082530504330779702448521044017182541172844211189055905306211097031742533585383766300470825237302704152752051389447683722574983792441635824056425407869004512805137655555477659978590387061161176177353317419196917072251254905161170988251094152898188738172265731384062781846521887336670939674033838941242088802725297559777828932083872754630878224377043416874888056129904695693786457342682094640118516952190524450788495897280893466663437122977492232021730616468692324852165378288386844446035926501101568486880744585648995924306542768509664760437456601361075815374241058845038611612363286694944323757288157195087691388331930783454513579181645269811904657027439923567557585834629981560781883899806995170087171067871406290019909762608089649321613678054081278581606279747838830269203817191144100031004346268228904097466322104436061589989605799517425910953378429906227794888435425830513354284982709263662950463628158600936829585739738961200034110335131154337683889541494652604205460056413267062037677621221281801102900773029243381279787575156998231904539493479657751188255545299257859495623145902855178670040986830252701815221495387027274581842395738276172133325331124745505788309129574910250885778104805033324497640390599699545992995886919526764342839718275849090671122006725552731618354829714243339891561311355407470186450506646290721912178711447889817829147406324153469777801000407263598361700679712423909017918324196860669074012859707782452001123963466355294705431427623373328104054485860361031369755292806176044741333588972120944339634338487259085926615703759383917475167950026933458212748996813420006311732070406518232243107381947437087360419957468310093223670081514157894432744063100226452693136476457030462507832681506500979636230592883233846391208770173665197646779069894158509385433489001498776896420404738612584862699525035944679909060567922731211685881499000227773893115903356853566734768771590525495127528289476697167622799720996630718372854051231489927918708495938395904013434211181136250071915684853906601964277048707362746030541151824031430396143906868886126040075594392151540395929672400334419098251192025429818602617767903865781938798388310033187884761223828005345980665105530613118468108240038710212916121361652811034644488913602965383945482668760498097965746196509184435142918633149975181236604682238488999619176964336715239696346383836532149037715977)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [134831242885678234715534963403081954618493624231373,38182514128555773948878155369027630123334705116159155440229567157699402779184430897226566264980712199283833677262,122767925149700321461904377968351643950670118205086033287020399639927413046303268397251855778085709269,41979636580850028683124861942517365931035144298928066015517316660647769857218698413044499173688375323459808225629314815731158,38633489352895717267326606024502428843009535257959971426674246583281371099630310959777348858907396652041356027351,26936278010966315509361283783239128,41979636580850028444601005879783654157362923148955789462243966196353039604140870179457854493581393770575781360768975129126361,1916619174420104947247400488944913374553563,14318020414760583208986766546614453292390000104,213359267620377243751977318556067472877,45615424231674233048614062922359731891759644061219917739162504394435367701375968161527691138278166037306333190490939312940526,117293223237707397181814459400811894284650367002096,42269215117471162128214846781695473,14318020414761881342653954210655920259739002359,25124363609034708106221855267048851209122981772343633930033975977852628655354577768852400938983462487018381278366140633551744749023634936,538044765521091256347545922242264493119974891155570799488857774600626180106251360505857943733883643714233433856467467493319315488086123234277850741601314303]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23228616448589382455904808587027051604125631711682201457144031607245274415368906596840645368129038256207596725885431402111031202482538318864644375711896732237620170812449073198360935372266315005556918485243007396377286905024365579386202360384563783658093870271649705929969005649710693175839011801234102941563167166119276803408896273643168470350214948020822332087554072520009562332776408389026431131360467313745891349151530309831949778792494213395607740119647788573118335218339339691604340359257157896535097991526246616900063196342151233276544511772134783204288560197307914115478126700130886206934565712320579773498652691858619537768921934560970889402704566536551425491240019931736539617850930425935652618586781435212404183275201910455281911914122730560003890816028227555316975485653709172725264749063209930787295065435370926778887713463944250737705748970941431378836255496743347433803216347471104216378447720163668834750698559799129227765287237015790123832414264892119265544236498572982346978650887821753973526509999804152013017487786010912717806977554896871485073193231836848822056438643314001895787623063887638983203674177700240915114758342226814361981723058842616663121895799710941503976277828874036438171725532341753048384302041167051101587634698403583820633621150087283467179572096019015492340533132434937425597964133413793996976258034507340394717312652489022184906898363933972509518675426553540170257899842291029737738152436131888396359071345842479361758133773624870957268265826708738636866198869975739384600888735987077483663217139735579933346161697731428795491326540449925750370027484115385583433051855325559034311618941412348881010799359481953080184176354464806522788233080769393504602178602164518069986604660622293084118175267387683382713691357669458145997119682030611130476344466995568090583163708942583825472982112652899127143670677591549231312959667062510081009653363955271405335245353340909291299797211441144256474827409626160466604851412750953581619348386975866083577716148447653721333353182615714372965758463519033311578307334525483992212752894706605173094231687512209893636472180791914445555665800309871777565019159962255639700336162533408212482353190207079221039335953456427934314676219047140949453649784847968926885635895874964447415267773166841351437677546942793433628129279593994164292575577987790733550864909647832723720264835772016672649903614162881466804494684179568966115511527489443867069353535927504240960682864561828742615543405340443777961605051349207570026823107584991282986882410216663011387087671877321953897374353386066897905635608677562608439270511293849108547958805122950680817971509376399907641030520162747818187521371325291111916378133437867118023944237476092505403906359014365670690211083613599135401079981018534481750932174298950646306864701508498705387412)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2582562669242246015755757526340679429856065280912745777058659024807805287237700140958705860566421846664874651971424986655,315254232085235109345185253062777624780560363304929661481055875711142806175015048122049984322279988136948463504041504,2582562669242246015755757593106571585205926717013560376775923306402928908384152408743452053249847678606159535437588309537,2582562669242246015755757593106570590195181244447321660364437631430733358032426691808845228605623327707998533838457382434,312791456391266514116735370125077779059866027195444163238016855097025399691056937709456691763577884124361908455319075,2384669249790842434108362093356583647513213227396876409951958261991396140587100897985013920941515877446101867452829165855838532904484,38483182627592176433738434211643422558512928151172518300986814679960740896835724443781308493947137656471603488293,2562387610757402067555719516641380258777876687912479873409493719263391022652235124367861515397617122426181829273795536423,38483182627592176433738430232996763588168550728616174125315550575904473418021616771568325846686815842034048411176,312791155741119941210241056088772195177641021094411188761078347932916933528781355315591417390708931011236367524013609,40989747229147150318490307924401490542571133187258193389879186104367576763293150644410555329137687582068815505048482070242859,2750775372360507202112069292939278324737088491460201573784881439179894383617480274563111412765378671450716969642685035925615046403628,315254232085284384550766817494763712714073685572223716472126739696980468220522830630772383091882383405145864020272685,40989747229147150318490307924401490542571133187258192837699025275478351194913353624322567135893311627394952170903189126751790,373681555305881473697714590097347842257314630417999252076550854382620690953234149486982565562119199108857601581820696571211261573,87771913553172130671944342334469702105019407310794634304208069937368165059113253625675644945716848456,186104251956814728986173456724032464713,3061199301231065208406914174887428293872329147358514082291651549552864261266715158816348938088497066682143725798070247913914470868822,41649088418933492823397158350245163660846956647984068816208439631661236385673071965656678573495763862638726794080509732431703,43567457716127400073773138435024728,2562385147831254558394294731446628749647105043228761184763619599587554833221966345163196755953511820779754477469409847129,6459061066425123020733225067328287312003809239894456613249449793037495768830291250209934544302228968944281435,38182514128550852534496689635305659763467535213217359353390936989680427557201217332929244194251265016459627177820,89959164277955142596316844561587323470372576741687846740633840543778118058312629548899158122739902402,233962301564954213651295157563810949059,4660951425692827952360867083145107215828831408758126662132680736782299550622483937583159831165443196233820112,4660951425692827980883847389589842954668101634156444698948815424014310821818299484433159917981388501598447569,38182514119591873565866954232614966958617404223441841392492274420015489271183650547282975027318881984239416485842,1922010520655514317940745961476522332235735,649255884387178847676770266,8032705809558558070325701127546843,10304583296148534797668020740270049,568963797081644042624528163399518206597594537140344992618862120432944890417300061890811030377995805239286,568963797081644037153426157610486720682230396576919707672361903657385285928608263893032185822624027355131,1512216050855854126260940206217138322143070726253466006174712821192785788672106148823485713288835986325833308567112478868153700244648691119532031]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 43842133886674706109399063598925140672352716546675464255868467323140071141314600847120492719135270138367332489754979610704784176054350530328997965436319659964645705477954085810431290837307222718224254759468903173001064072746125370446414801635930234027998403486591226181392294213566001062735629157606151287474044450682222986996352596550872830321141846136242021451459688830959736472645916906362888032957823736756411953984017974525059679615234241372638847290709081677738420457333782629957181356432597510594849334282129667551285073751269425951975155646143459410990861389475294348629286953266860029301873061681720377258244659141987911618739008079459812585553581003905063909412390617071542495296986827099939239176430105866499744073295854105567968845791394164542056089539386488149668365740748552972756840791812770226978573451100168947986607908683237272238212139895328586880396572214298916796452449677846026038163558940131307706446756296589861582937135783718631041085508636989977090110287816694590830771913625367180285297482960924592815676668384306772925113228118313849871471622974857791076174324373203832704550380305539211683448866449626080501850214583145912356185057622206741622741896337254869597443435958666858399038977788466709864574378865462323046859575084645855776032829363703371093086049820250975776681541819994714151276942689749903727541751251488933638162011584443806826029989339866124485069010778304732793022247703603451612808260055659539279954181645966227581253057827389094353187011962753031847858054638784067370689307210195838177354206676920037669387260494471430400767569308437315365780416609979809333696893218330477933560889397016681413691789511507544592707855063511265853041840585448311286068311974447757900014926717277776649249981409048937497781837763634684343127369219219128715437955276189360429185748131068985232387457265693906361508420207250838748970232964412304127801017626027765645396507728747914204581861730123826256730257585585706502520278878284643727997604601901594472822308569086278873992128832748953732648839294389903292836997010031135036856674579751967152346391967613271899429335383493790384409422013928190024744212174247963519650879193791847203650265618428638163538630623742553340245809821152750333829120673090876084486636034303477414976369907104328099386914937401444279707683753216673826329008943565539840312193355051314331535160808585806225435758906447240117266621209113527791175538234688898683439810394677267103723281350032639694817950265341649942090444577795141870470926606520120447527740589923472848201198323752973156170748194948870759696125948579447994698521574376407103474687483780212286405303665400974313170306260427049070675538870572292189410002944534936133634350549217888852530362872200471615553317020662820934233946156571570809331627839740567164058557567171042575333025621294387211709929164000844860396081736176830969125702760536506622047160740393493251212131060333254663560810935401932863748705740)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [233962301555048275485372888293210630169,38182514128555774482887142035668758146260806041882369974901247662242249654273541540581369822693896863128586659866,312791155337426096830383908004861692412475694289277503087446356415391848110196512853069722631556180749759160340555803,41979636580850028591405075826180380643212674758319303362676226780559116982888691063020575784275420310027615909998339530270748,312791155594304672539232312901951484848937204185583154372620021330146402561548867799318423667431351019370531942148125,568963797081644055554932310053970902637532988957686838232646493542646241826220136367787054206859153090590,38182514128555774015639977927969677622349807817292844905559633396724456228358189829470804808178776545605630142495,568963797615653039237634019618177150630962714611433478134452435633649047826791078566543256795503652874272,651402597448225510124573621878644240433536509601782461798716944259090246116143911287743500722453024624030412791982115,79967838809709166571133396226566492215303068256639233084038058124022612675749918288159956130837330236351998699556,20991059103942202042241064750086774654918663271366511962520684988585298291295730698220114849343407271388689721266492374362149,20991059103942202757841753175520641126158492147149718816924161826938438582147526395827999256084587651183565026097256795842598,41979636580850028683145020465783241104661510443541179087573066625224848656823675158499684143811989652331596711569254076491815,38182514079275646585740223145124718312069786900546573615847635601678907264771142720129977915139232411564334229544,41979636580850028591405075826180376569140722089347130825784849961802794879951903731148074511994521601265016383324927163476009,2955837852688968134829719559098959938721215016040139488754629210976642665864862165306114570101623556734188355745637128467041560406059,312791155337426096830383908004861692412475694289277503087446356415393675031877335979845127290534805966854492631705644,38182514079275646585740223145124718312069786900546570201104291554613218074603393376448156089250231613535400601645,655096535529137492550724781888032704227762735158388600719667148203436371438354681182672531408883362536448242837727278,5003421929948979721770263177655447968247137443055593915460191599117120888900170831445029404130548404976718210985797724207,4660951425692827952360867083145107215828831408758126122646354750278794004656846749074090207348533404907972656,79516918633816590591378615951982939506046937207248835668788689484752227309099598545867126553033816482426392782897,3061200655156321280779615250733410241172121037647129050701887508586045680878917177776162758640758353450344677329523413765458229307442,3039017943512814496416221922461884839030854408602411246894976900113667762607215396066147786152041051464741265795399802011387726768179,568963797081644037153426157610486720682230396576919692705853583710774379851391746044822349803873674307636,41979636580850028591405075826180225821017835493053300583413276435593441148711228989454354460039444189677861344776778923747381,38182514079275646585740223145124718312069786900546572008909591342688631722809050378967375392936238628771498928183,41979616403327414577324068919615438954102597564986978197330377134068893884994264459142022050917608097552063798212484676036664,114631099423302083069339219000804281952599709466552388892162457958748313900692007173953846849960473845315309562224653171753364503996540233786,171958756179494519130038802432710857973093689519019625612186565089922978347635599406062652921806296209779318506230116120820557883,312791155337426096830383908004861692412475694289277531061827348964822688818079088733598133708450564864818367237826620,171958756179494519130038802432710857973093689519019622897978108866092644906158826323382599484199131480075607630094345251057674301,43962784309696056024887602489153649975573154418012318843963626413860700862866898400795672027632902789989663639676584242292798,2562385144524194585234504974375826984243000887617761534455198633605185054713393956540521210329661555641324904686031054911,104211139471800262686424104271131509707057065128203107235240826650605774341780181610572500559819659920236208053354686243740564643754625050689,4660951425692827952360867083145107215828831408758126465931346599449295864600551898311960990251338225145718851,41979636580850028591405075826180380645699290940368236573453138021293221183390971817007314371477740194493413395061006407936068,2700651024622568823261069489825866424166471,30506001937269170763403694930831432,670519418852818419599937131864558449791522447330224205,3722383904491545510405557627927971196175464966139537231544155034495083253270822699694868809270452197596337269289831737423,70910383605597295839413189349770187769251071194081769012963412,44997404164303305083321460570770432514618328326669479685761109,312791155741119941210241056084793548518670676716988632416902676668812877261302541207919204408061670689421929968937046,568963797081644037153426157610486720682230396576919692705853583710774379689132469215608986412295664019881,312791155337426096830383908004861692412475694289277494859521418432568817054748435655649380869907499920839988914268586,38182514079275646585740223145124718312069786900546569196718923148506935659291593818090126439987345991364344129963,38182514079275646585740223145124718312069786900546569196718923148506935670183953278636246897807136642521297430956,4660951425692827952360867083145107215828831408758126122646352557937113232821514063607588192560946588583831981,204451227295550740930724148484107300099095429512455537467849512086562771457679668903853504608823504920458675218419019425500998062,38182514079275646585740223145124718312069786900546569196718920153158214912346136428480985002051664784057251768752,568963797081644037153426157610486720682230396576919692705853583710763080602081656795933506276625376979377,568963797081644037153426157610486720682230396576919692705853583710762415988083770382921426454411737147826,4660951425692827952360867083145107215828831408758126122646352557937113232156900065721175180481124374675564979,4660951425692827952360867083145107215828831408758126465931346599449295851307217076881911501652541650461895092,4660951425692827952360867083145107215828831408758126122646352557758571156292252981992307739508259859455912373,4660951425692827952360867083145107215828831408758126122646352557937113232821514063613633116933027904815737270,568963797081644037153426157610486720682230396576919692705853583732557769057611331516036756865638012660151,15991860620633974011185837051405628523128625518626034701191444392261848833620176203379153485714754085753058307671894858975781601388112312,568963797081644037153426157610486720682230396576919692705853583710763080602081656795933506276627256027577,568963797081644037153426157610486720682230396576919734610760082940587872474025522080311462604068146489786,51971345109285104324532614252518667306123936641978426058869656534083524361293981646025782097973435095596763974236828016117226879777715537505656510720443,74707103424295780140705778957875497898410526182817269917444871785069846471672372792772605950938810988190853343743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3756196990738452210897737041949722941030397455056143465239010939600221237440287597448346308480869385532165723405807607846512827640224329680271213487784003846804085631077407958946289290902167114705892752806485691034215592243730608150514988776518187940305453692387241558717954835548535413705588071157729221691617088305242908583420325442681783886248097279854887187962681176307871593675617066911565168916157832655691402579919802253626398265679012517356147194469286546493057335437291691785222719310038866025502014586903560370543285233001101355237849775521063137209665518113161917107440235424418151707391347490148893729125130076957654955949495913170251475726430200687473699459500054827555271382926332202120131637742627518991844153082193154635908337775209328667687300126867855184991713069161649988688992936250589863792276982080421885664626393362985504695782316749574173171735457510124194508154388748186588241191932566478872899391587212761903144528835077757388721702319211126196598448608987140220377564026729281263223965903620799203326047639574393121480186266047394156473447044289006102487839505696644154892378437277772642680212896845975110680916292264513094594120677525742386379318828911584215310087823160397395576820602196849718490707184057141472239099884222898188409341466409110066536324950178611564846055288347176919593193395716692428091715694007345103675058282018794178590742167310888469649308706837043763136199041198533924252720996551983225448623032169721336694692651375960824001910742846921309339788257312505238915918363855092794122135158815513875290282828457508034619942423727437222549383601439067292176556351833334435885972410199982037542967169705378226503927495525270947359237589978056957039723484140501831204491244033270042362176821249193372161506108259792742549038842264830963954513518035694736681679139891285317955846717748549765954270284982182156208283679912981856694483785948783295570639910225539652418296408578831449088302798675169785027766151398699342513453330556940438127089151966196124590023467781219124637058572291871549123853370460525408461759491021010782563994409301379408561721800144123575381517533019715254988769656080770756838909575742892290304571027080241633800021168161895622297044929293452641809733329996124223930220734297280112692472723283895451849890176340242098022762588991880186023199028950804223849476167094508701628618750407272445357860025691780906227169293253925975379887253350798526705137581160516043707810879005878752457426817159312593689685924464298361249328600101685204541133764477580533696400213760287849786025824856664968129448581533744356614109506748856474157317541022479659802514430911061661222713934912543027390912881293044538808832346944840553114463165277213618125377524029500190205306577565722799093255429986946324265124175760160461073570588337112783293479944364128433926313087133006615475190367052762161224090343139282615588449645237777552569022927161739814890273152984927075058294414272490102610971878588189725061336277311002766924006209869929857937336392004288731809976927036777671309055651105278369007756771436298898314378777212912228503970980227897823387465670508153592)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [312791155337426096830383908004861692412475694289277494859521418432568817054748435655649380869907499920831192015940191,2582562669242502894328458404340358257530568563068630444245944514494595389143393978505078357096057838384082582978890410648,44998507641921077914087673383499475164778208512481631517387420,38182514079275646585740223145124718312069786900546569196718923148506935659291593818090126439987345978169936161522,670513572756935440783799372440921282776309748688071412,135891429498398393008139391331057372142789134790445307905575023278387131041499523936592934840224033525,233962301564954213651187057964654045942,4277164151737183471561560533342740514152260888952381214998245410608716609214760587742710731403865454925550467908508953344,774433390934543376036474310984453840838472222232855176288730846485871748358058339233165177936941567888353938295310206741005883987936847704730593,2795024364520723060418154116241959731931806778884074743107055107118360194331491313404299275415869137277857963956954455444299335183332,2562385147831254558394294364319779397343205926818723272296452383653144662524586059178455574991967552047619300313251556326,2351397213461392682884856221405906363556723387830056236225113386719420036615338204322117573132917063795753018042876137015311949999085,69453588510942875629080341505186367270780077707143517176007517542819138066411844309186180253495700463,233964979793759845842855070124351204337,2562385144524194607635233706186752029449851470260295177065614556969719267884749458510401166966346294219506741425295436799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 83048748630249250930450829905645675817977771863338899784425037313158450721909047573432709592272262695377664254263504052112352437377430188510775525089980344550268056517935845307268002947478706103275157299468712674696045057412359635468184365101127992041481660624114738140230808534910871530991715380280946445980741584821532002013508655326194295686826287477269670132016071201751393272526933109757387991922873447144028919816338995326502129511748983142015533445061077813415889049752779895942430435841202070018844703567549543558759143296776361439507930317620796986370515651014525046305037676705505524635162321845913829973568277115731776348163268616481003356710819916998957621667824141226870413277113642459320614968625259537071538696195198089663677906138887218265143501677871470324031293688031774976004491170355124740176705167724879011667067441488599329356254107196743873278176300279806060580098852348246326763989232198757016003408748578755665207645679578727614519429719243384494686067189700259630565418475789855792642147192464683730148503051892400989231136058812774185144170534873708436030796301932700063994801460986889973040433800315298524753480008594259837881058949308473614589902740815165904969379419078968382219714088282126597497028025433483456082018526525440526436761236752067111944838882460067840778077173105647144423440459445625473884314257471013838383396392540429104287983959622303179720374377409963004186880734800037839374878418781084761407707932800606594832186961581198410987073758677734972522744673293022638835059403268458447045279476726553947667205012342895987901022862947979791769192880667911741016568198393743366529359687800535740515199763024755892338758452286458301323898690309125253106190129971803478488887647461961037736106746272470627489305459926503759527994367539127142534425196945047174072123457685211982535483118570615210836695433633503233584584475138299233750346331754015203568775483576838100848823188097791829235333346852221597616409095076839255971567444414017513037163950905996713953820969420703944676676838906711460522270238763384006557374225281795934455539735384745748484880961588151638656157527770811770401334156085663188788010741775747534570781812783540027178226277457005523554119727590799168532807329671063747406548726588038178511286128714405879029704707718338119398074200460161160669448439715366995043707709148580277948137359103151323238438775576362417499274342498254491238931598492103897850184271068524849841006432494324505694997522563632816224207396967248528742841758437042867215827056662656283174623887052711770011432993438193255876344774370114849909572279120929261423747610708284830059674812839783440631414432971016845167763879480969748340021048378696008889946611248569624072724532692330690078818982041884769993963136937100288616023570624012016174146444464359877116718240811064192538097145590076816524862090076537102305886078501470)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [568963797815958862357076234303395597449791688955834140713095897844809067935978995138432543490967391546809,233962301555014424234258105368425573819,951960969014134770864398944043779166434403580002830312459303092834439931884605582995178820846071157206473,1219656418840022780357387347734582108728778,287035792658861410282422269339290928142912687391531215765695210190046274299656507456801910072209978104888368972692671272681844171,568963797081644037153426157610486720682230396576919734610760082940587872474025522080311462604070025539021,4660951425692827952360867083145107215828831408758126122646352923401725544347118385997329887693767819332267470,258604932258865145737855546977471983833352594479292794260037535591757064996740201025919681153330303158912704389008222719133724111,468094438073623016411401136898524836414954693464652073503379681622799856715643407456263927461580316217839431070463849996790440853951033379860828694441384751985846234580,233962301555048275485264786507111640559,233962301555043439781986336797243518451,568963797081644037153851146086101034821457341156139281582179311234679238635173501571347656285468271685115,1957678793817549004186680835652676866744570992214139418413059947395126509025252549462461739908323592715117746366788832807763363081727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 852840556027887034524622385273475237975370406570359401199444295858806202156784279237695955638499464610150899737931840912026652483008820830718331362990741518545896389906157843757410729973770715068776206716296731263016247858068393591194282836788041592804760179272200425378601013617732730822562107484554673307453841874792367364389578719412054331528978605514806839392324494839062624012860256423537552197642082476963533257440083922902319515033629147151261734930072110962065933917223049980934845297771483259873054539504458038430362715581327941820877819689660375362142643799501760752572121009752852314641111296051553538171271571476556301658852356713679598320259091997935878893010579271977550683259780120573054879715134918363423336289693784594443833995816578577079448545235921851060788740980443277692641984763068317818193604210823100560779582485734480662831574628904609066345991082912482861393204336691367136982964341703857734893939402189726970960121295067434418015347814778085262507063756935838218414253581364777895887635096941344569559480049606651703826886452276254268908749596569209167586928436970610959258658665129532478851966536387727580511727286543565416286586647112313514451881828060722700349611191787618954505697267913963864477199995779694086092442908873793621362082794789478205558765821287946676916744812007032746500446428065771794469901657183727107414914622661196086338298381099578596567225907791793870759778276061806413871441052360802333225581555883033747263010996644394164860706191431391931475646392408894025022227296911456620028653647912596475480471290317206547388724669523456014986108850438696048606488468859069460591388914430677986332637491128294733358329855494110460681366600779698782085763782118171237606793056095641788506325029983577058348586547031149084967377278157764174479263712797083177562842924452350322667159664986333377668693033366810685644905974240905034469226359102688382781097314980356835788868704482195957509525454473238070398866844545624433104410493140301410511504364889126132033244093061792855033966872421637072384097492679573772992107952913697053894090350517833169263620533868411107832515262022948937124509204236410309314356501429027249104628673365870223569270133592086715839853949745550654986260928482150245173501196019549219933892532572803696205636218658943979666865237778056314482868527042120314006823479943228454857452042645776253667177208664867373876527557202922528419100249018013335146701665560314682167281191319224496925647714978289764141316962046545163887804875044959962088261413755434810126179100088677784176499217347355976021878475700729908341995273893138908652372782282635578833929156270657102625791355832303759140557544847855647596634408653995216904719138719455051791835098606124833225504900883103702124840809712831102938295473340642027564044469460976919947203633722588196514032550529826771148278051791245852670668675477948743212067374891124)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221253777206497690471375144820223483896204485292624024355168800966238294706332178717666815849]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 362 s15 11776 (Replay.Compact.unpack 362 11776 2360941896473458725475121357988128250551358416283080649975255976085454116836857785838350191970498557103406332926503542879697500780720238467970154812295365737152854157865089381938841531633801189929139141047858412165805840563798349142668136767549736384151117425359263941106577645941417992983916246282253846789210502028633742463775269274808136004952091357701550731169740540501398513332706011579762413559785742223504943372594918272726960422797597344520144349436250307922046701156544613458992998010676328341406751621812499046936137649782444358824411964576695125976822082107693924571618548239145763169427006475419500435899836350829282462199130331033881826616640913894954956702634660317386129762058265304414014382304262679595303823239119544593076334774887654817059489152888004565322189473124722700575576589125854873834142757426423148154026868509746902280648524626464695165277303630985272895371800405430828368396023837871517562232122371494281304379174753833983391392772421476996551672819594655037828012462633311923905906629725990911235805898594447662116444239528545414971861074418563721192095958669025934642513942467105739736055037038368521619398821836879975810394989955101484384740070075761175979523407740700607532794064597556278280388825106667534040924811966812495808202706345085389019385852121217915412401115230573837977700589662165862106390372184470944843855610430108296375402995635503028553937556344763553977174852400193399141715119209655527291620055873043409517701377914640416201054763183089878902811199344800417512777538829627493900397343130177720372909499160457184412991505674493353913266694774155039699820807413619721536448099911130971757045718194024368024497036507982996719253949603534979970868799452125137198970346459532817351308374034689884173151498164773935897670684938134385563259975168885853590181550861903810716182392533850484408474431101105669098054537486071633190881743636285253930802457273811293674212238322432427945052836278233285147907401733870552866755523765457770170204515092750196352752556208673926445213679880166709589659232992733793905539509637708282214979387811569565)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967241240388821727971106939712854871974315131152080575004680 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12137
  rw [show get s16 12137 = 32566525340634699967241240388821727971106939712854871974315131152080575004680 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967241240388821727971106939712854871974315131152080575004680)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967241240388821727971106939712854871974315131152080575004680 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967241240388821727971106939712854871974315131152080575004680 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b12,b13,b20,b22,b36,b39,b48,b49,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
    exact eq.mpr (j13.mpr trivial)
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b12 b13 b20 b22 b36 b39 b48 b49 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
