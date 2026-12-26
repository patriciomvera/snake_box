import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 30238650343447)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 53328528793625)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 4358439) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95110776053797)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529286403885239795752) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823216705591)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 51132995510293)) (.fork (leaf 117104230178885) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 52232641372183)) (.fork (leaf 846815668756404478836625522710) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 67626341195803)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 70926084202605))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975260727) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002875)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243729007) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826438225983)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4505991))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110512261111941))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 88520417992841)) (.fork (leaf 114909770817679) (.fork (leaf 88520417976457) (leaf 114909770817673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 87421711769627)) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 105014166282395) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4456873) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (leaf 105015105904807))) (.fork (.fork (leaf 105015105904687) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 1074605100974805312646807699506) (leaf 4555187))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 105015911276699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (leaf 138001260044443))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4522431) (.fork (leaf 4555199) (leaf 106115691421857)))) (.fork (.fork (leaf 141300197744829) (leaf 141300197744801)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728417) (leaf 141300197695649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 114912858284231)) (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 119311039013061)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (leaf 122609573945543))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (leaf 114912858317001))) (.fork (.fork (leaf 114912858316945) (leaf 120410953392339)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4538837)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762026697))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 129208120270947)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 135805324288227) (leaf 128108608643239)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4555239) (leaf 136904835915945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 1208304440598833875863278780520) (leaf 4473321))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775440087) (.fork (leaf 141303956300021) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (leaf 141303956283625)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1712209))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 286731) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 13690830859)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 16 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 14362435670))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 136349106503696)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 1 42 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3514507) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4137099) (leaf 4169739)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18858770448) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 33891155984) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3793043) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2547747) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩,⟨(endpointC h 8 1 38 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 26 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3793059)))) (.fork (.fork (leaf 4136995) (leaf 4169763)) (.fork (leaf 18322145326) (.fork (leaf 20872282158) (leaf 21543370798)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32549224494) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 49 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 31072878644) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33891467318) (leaf 34159902774))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (leaf 18322391116))) (.fork (.fork (leaf 18859262028) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 22080487500))))) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 28522938444))) (.fork (.fork (leaf 30133551180) (leaf 31475728460)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 41 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 26912391252)))) (.fork (.fork (leaf 29328310356) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 18859343958)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 29328326742) (leaf 30133633110))) (.fork (.fork (leaf 34160164950) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20872888440) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 26 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 23020404860) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79715733987337) (.fork (leaf 79716807745551) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 30238650343447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 53328528793625))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))))) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 4358439) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95110776053797)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)) (.fork (leaf 4210991) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 31339772813337)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 772530199529286403885239795752) (leaf 4374841))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823216705591)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 51132995510293)) (.fork (leaf 117104230178885) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 52232641372183)) (.fork (leaf 846815668756404478836625522710) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034775) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66527500755017) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 70926084202605))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 65428794531939)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975260727) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002875)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4391293) (leaf 70927023824959)) (.fork (leaf 69827243729007) (.fork (leaf 69827243663455) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826438225983)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 965653078595662189055595044870) (leaf 4505991))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (leaf 110512261111941))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 88520417992841)) (.fork (leaf 114909770817679) (.fork (leaf 88520417976457) (leaf 114909770817673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 114909770817553)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 87421711769627)) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 105014166282395) (leaf 105014032031887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936))) (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 4424097)) (.fork (leaf 4456865) (.fork (leaf 4489633) (leaf 4522401))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (leaf 105015105904807))) (.fork (.fork (leaf 105015105904687) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 1074605100974805312646807699506) (leaf 4555187))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 105015911276699)))))) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (leaf 138001260044443))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4522431) (.fork (leaf 4555199) (leaf 106115691421857)))) (.fork (.fork (leaf 141300197744829) (leaf 141300197744801)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728417) (leaf 141300197695649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 114912858284231)) (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 119311039013061)))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (leaf 122609573945543))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (leaf 114912858317001))) (.fork (.fork (leaf 114912858316945) (leaf 120410953392339)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4538837)))) (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762026697))) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 121510733455565)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 139103053717709)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 122610245099727) (.fork (leaf 4563499) (leaf 129208120270947)))))) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 135805324288227) (leaf 128108608643239)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4555239) (leaf 136904835915945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 1208304440598833875863278780520) (leaf 4473321))) (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 131407411798191)) (.fork (leaf 131407143362735) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775440087) (.fork (leaf 141303956300021) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (leaf 141303956283625)) (.fork (leaf 141303956283609) (.fork (leaf 136905641238745) (leaf 1247920940039696207939779362936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1712209))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138003004481621) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 286731) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 14362435670))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 16643981379) (leaf 16644595832)))))) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2891787) (leaf 3022859)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3514507) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4137099) (leaf 4169739)))))) (.fork (.fork (.fork (.fork (leaf 18858770448) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 25301221392) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 33891155984) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (leaf 2695315) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3793043) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2547747) (.fork (leaf 2629667) (leaf 2629795)))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (leaf 3022883))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3793059)))) (.fork (.fork (leaf 4136995) (leaf 4169763)) (.fork (leaf 18322145326) (.fork (leaf 20872282158) (leaf 21543370798))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32549224494) (leaf 33891401774)) (.fork (leaf 34159837230) (leaf 18322194484))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 24764645428)))))) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 31072878644) (leaf 33891450932)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 23690919990)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 30133370934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 31072895030)) (.fork (leaf 33891467318) (leaf 34159902774))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 23691001920))))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (.fork (leaf 29328146496) (leaf 30133452864)))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 2236483) (leaf 2236611)))))) (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2302147)) (.fork (leaf 2482243) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2793539) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3580099)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (leaf 18322391116))) (.fork (.fork (leaf 18859262028) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 22080487500))))) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 28522938444))) (.fork (.fork (leaf 30133551180) (leaf 31475728460)) (.fork (leaf 33891647564) (.fork (leaf 34160083020) (leaf 18322407502)))))) (.fork (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 22080503886) (leaf 23691116622))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 34160099406))))) (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 26912391252)))) (.fork (.fork (leaf 29328310356) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 18859343958))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 28523020374)) (.fork (leaf 29328326742) (leaf 30133633110))) (.fork (.fork (leaf 34160164950) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20872888440) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 28523298936)))) (.fork (.fork (leaf 29328605304) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 31073435768) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 23020404860) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 31610339452) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104833,26861107753999117488130,29856945013238511299420266272559120,170826000649884076161722269654402371604,745380824039632682951760756952333703772240375624273950,244597423605448176702958263867608043615,14146718041522755733426112473421670208362824039231290015975586923939740597742301450406,186104251986542214742887145169368649896,244597423605448176703030374238472605865,29858083935002714665165517558812844,249914984625695158228834904699001540782,26861107767210439053492,38133366582021425159386365506031814,9991871886112565771135589411259708337692709063,1911588589766211018007340781781,20852812937402332620132219920748761,186104251986542214890497141950568992986,186104251986539797038821883895200616667,745384844551846867493296170711402332502250968880517408,252573765106094788093570493781053444407,1022703472242938466525377280810296094463725283277123113283102758315851181898649933713372188987,1927429783600185647612524529085814716567869,22717804197570936019325552790081855,2795589178279578608743152335584827031729545696354209435971,43567507215594198805125342282715461,42512821916204311943080085215842635,6277796229280934784915569222386427811999465808485388652885,20203458987565664189559851069346138,2466242550864079988654623822176,28272680758903348825139173667650741573506195669907337489506648113216721268,16227383606804815303860664960029045,141578765545844340005393076749823316345,1393963411845533490945449644378589418361227,51427706686324176493350459983119993995390011595059018532163991,206050380169896251046883095051997319577,128285836808391485542111762608154907085,16227898661188962097046248350814670,2545510607487525561280057610718,3763488851832612090560235606496,8578345644592147488084034416117918006295949072871710902431867405897876029338948014945491459609061,769331913898111146613284242832763495065769027457946088,32617681022448050770409,2341300876828104719811335405163223560131050,19180040270022906191279623248289334568771031532,8377986852074668323054256360611232418782115303000218331934234423964926883592488833454858418885102,9991801077471480258123268253525840161850528247,670545728959978360092214962851142381522526596875719167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 67265996522283299969055133268775459612808166976221639753086448455627594984647847475164186199920921347634513111186169660163039585549015084987866901338056340260963118702860617486276586759316213068927418892755866099594060964328266705618824069701534854511008043227568221698959022817241941347270216910092627636047447904518505378578947426082561715457433121487856618568551456207791920423433624447143759444526484992422380848974169108180114242236964659898162030588525129617899365693083741574479659179548842485215124276237249274049112718522623325106189400409934572379489544976338798741517902523980566700719181398039547946192198270426973475028678282139147753843405622379140179593828974501986562008135502398667284173709341292603252866198291600370967312054206439093835898943387089838215033653109469203940989185401392641375444629110188497564398166134132284747107068701010912880508117740164887492445233480611273151811822637478547501909346622077842893262603917837250519320713952360662410317354241471176494535436660063723880984068679150398544308567731345577345683650117751900505725977913984273150311709565376640358408584142332457255898927678878896462314189317916057505799615307527303945869533111319221261192273197881335816607858401394840274282545601655494312362417800003736949911063583471138910432603953890590508002813353267215033519687968837409451546359067101089498049519576590816918046214387042494587988738539893209431542288997168967025137051011532475831766473487405754142134877098995715206147897050254968083684016601206503743493789774958433349208112157363176927041797177082190281049344272115163665915837755444624007515344417771710707102684698327500489493658902483912799600550165339296657164948448331166235035017584574252028221642103809276945809085322859880601662066900286535771672928826252244321263519198207603342570970204362226675593368549447130489395838625886631761228975075447329959847262215731504259497269168297167208035654049258855472701001012212985023376214601129731560973461194869822737616592680421300200214830333556779994741755664108087061618038077926301987994138880069789371030376994464014964575359539461724406415141185205837823217177390154929552294493480033148329554331143222068015855198945541032755229777575189658159836106246222365671787662557813717968310780386723977417683340179887313686978788736847638574405932726770931548150789372623505362241399197519390984072623812677721415940109278163825078822795697769046996616641280042805544033392110215916544853331096911038424642874233071061274583090922706802061787905274379006632492767258887838537236535845832376391934375143611724497128653438235571782144694597968822491157196692038810710983163118336900547380106067100390446055965948532365474621722007566368476916792499691877913269494909131424559719256009080287552736434284505620924777552950917008700517211948931266622226840608718483817691034490545153962779020113574879937509461298253167784879202958394046463065560586046132543252508903387345512038986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4536095224758256227553485591046,32886730854116157514563312765433374896712696566311,249914984625687904231195323970551976635,25151990491887668129870123727786697,68632468231079132510420096486587970403097292968805929320349329053858019778860404920950686147189773194,334986226631124635566015799560618382219,164839038527492063112443203082755150747,20528264761449158454122476777116577,4697647402727949497610734413953436871118788427216100882607600137617905603745547266726452830464917681125561304,90621710593179858157013408692688881005309314470876,6302379002870480583413427635218768884943944029893950739429,5493089661379546996714818255464852749194325987371779789820,1159821227100710351907985961541408064476159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 118153687539553001912054252230092112272042090446375249395829985318357073911505290855031368174245885020997670192377891444146761323554583186585701753276141291878778379350453740500854416436122063278723820693286714022339974318031410255479947867081981423677805297860345890407080889085997923949585539597808287499119801442710101129492352473874175258497198526692896471131520275201553340615034841439695923903892937371212308242736563341677688119885691984389192426422428093626781146648315213027145594473408037107881421063431107397822317011332128423501239535830488292553350363114548862561339393598780936103608934022232630633556398258832465962704637422558601500009958519777282393835164417808699935954631493490192811167149648912268090426037018924522749716139885504406117022164118193234182372657381750173674990075098339163724485924080073914910211720760792560229507548807343901110579433603142240201836157720979570903235036734254579239061309437401749518451485745105494608450721983061926563261422626075945936859110827067452130488784638371289934745305306836450941156161463404704049156278015620831273166630129230483007346990960308803428396916259620794367417130229869519786839646616085020885963737782715081327643092733890528082177199026714313919741928964411518609696660289274715504968041741641339632405647639880968812711583220492826673044153092511846865948606209435130107411435714151821548001704442356327733650527957557633225102775046857522324456745762818678520392770314581361542356417333487793343485329163080647595694686845179751276276076243856611003810618323808078678763570249698357255298332592042743822026182155431676597397596999630438680502447282420869848040578104757729646712646427308563431344694005369649037254287166984933044742601576690310203716117133366562596585125937471987253515216656941127184701697539123547223826876204051856023174503528198415104558679056577964939934313084476312059436127287130003220273121642439394605302545856244811401860072925356544078655700463830797068051223032615420850740697865212416515426137709970766228789441048797956355673467009229324145812582192605527504917042289597483959257226478593787724900358792311805328288595035950287937930515230793661539822729668223058073305622753131560102615984527717258149648669454922580752994314225975813433136891517445959239060839258187780331965740831557462645016259887479808929155194413439770327488146594362759950277604205753769801087144340744521696940600595698468219634747098531436168922320519735484787376371689676476083531395099655100083853678077416127806925221547895213771379374201210095861700079083701703773877188856633545911298767525076383673664403653184766742722637629914410413463617787168350857181450564869553994360177606124959196551587160243834522360000922054190142352098883593075786706334348049957900007169974173041876142911119376969572548580457187830)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [204715716399240931661029344854877541655,43567269502090665129625028923594009,22717804196366732980586532435137819,3169205089899514502266808702236,281811994949073091083036218040371123485,34400878286054996355003299541554464,334986226631124635566015735788138665249,204715715240452891677689824394535900450,140940973347,145237710116,3644650234838908657026756777255,36601799290457907303721,2439314167801031911181859215795346656302380,281815159004971260743622292214492960046,337644439194149424428049649083057313073,3644650234838908665822849799474,24989711405599679413259709092336948,147387618613,29856974738307892383682901658998074,146314007869,139865003326,146311648577,3644632100508856551023087981892,1287211731688800043706501192404475069912759643485246790,3723878398533872701730916635977,30506011848043778176203174583113035,2991094064391856910206391096653,10397551317006367000822953176407099044461141174114772587857,233962301564917945434128989302559872338,212692057929625910616795628322530792788,3169281252668872079474821174618,25962752021863400093065534578922845,212692057335377215059369014069516309855,875470296023690601510200566946201647216460725779438018569559479657,186104252075671479867369263687937561962,2341300876828104719811334990829858818790763,43162096766047774152942870219265388,24989711368122979023220606944548206,186104251986539797038821883895201076591,751328401830199965595201289394025873053751355124290928,43242750948432238402841872903017842,29856964834787577992554311409112435,29858083935000943687662457752917375,289792231345834419250932274953537066368,497488059383025226340432544411250306246876214433305346450146548927373624396365034611497281332826446194589675875833219,534427440467371607035988853826456155077493581860356928321878324171806220422847980255756086089015074130084237662066052,504875935544849192833306415355175139347621662194549907992216329215315679018157993696270922635259969109711687742756229,29856945013239396743135804331038089,285803329829594543882776625237187827082,29856945013238511299349896722158987,212690516010896621932307325074059302286,11403624617937882246727320447705601192386213237234599410486817289345762355418644974552227685628504844759351336205045455914018640182220176,265862395022569459364472591800288679314,2003742094175831478059071972453712238384534,22717804197572706780649241734026647,25962752089568706389893164498195865,169927248626021776299585706699866392875082746571212629756554270648445795520299956376893480378000976090405361541858872805734585755,2911758289621937579575088453020,37321971159045143031472553543996830,29856945013238511299404873109771679,169926009045196377857188135408597898252140551700870870655662426147984035029380208405002703701212203365542412690595974933075039649,244597424051106590845695162835050861987,34887794776707811614253449079100837,244597423595537402833829644264231376294,41657524977320113908159717963498964063937754142122,3961659608259324773984574608813,285803329997958016003047179914728379822,42594189297145527381072347183257008,35374632025900666463176820036081074,244591987919657472650655796081387279795,60728522873904446574759828599945868579318967954616259569922941720119427093420811925273789364515264332572414547380,685878901509536325152827545607791743319605768966001645190248874814599674304104403806605909602482535379292665797514677,44542568424457712653901311507502519,200727545010123037155373195676716570040,206045106198739534249954757431967028666,41945152189828673927506035142104509,11494529371944697779043174857761006538091540621462162095563748381255636260504292458037078831506985176889000017919093242328994738149103038,32453915510860388548708134814193087,200727545010068633427437175704557557186,676028399960437705349757785582755839868335834148385283523261801463538243861230101153752343038761306469091008799937988,20742921026022242947830719164982027635373502378420497370603503834217880443456732179486976903080061698547650133322558739682759,2911758290802529200292499756488,3941850149484205748954369037769,4476666848432088471460024292810,1383005856507937219655295756560047774142849795557299661,2674044785497858175912212895182,904031575804392245143645056591249485087655456158094800,265862475864968302991017218532130723282,24502874146735860711267074377717203,204715715824799277322554708348766393812,169926256971452802835332116503051395967776677949888615523154599328784842563823411033677783544730105746500948051723956696415049176,29856945022911245589494672979957209,244597423595537402833757533893366814170,662483960330427109682422575755749594567940619276411694664009502832298566104146836141927987654799631672938199703983579,20742921026022242947830719164982048009214710562649490266405735086759572316759945005689869289215290399027805595678028490446300,5538024652475905682225215779493935840201407159676393901955997686899291834238127597631700929764869469074995500919040349661,169926091707460607979033749200253873740237160520118154880726732408632161562212947006687786073264020595263894870062443027090216417,513495124400310485160992455377081554867482855159964224450830018397494430655673008517517793378516044406138137615635938,19262618231084535365007726760410063292310530496126640958825490546395094028937908637111526294468880595575676025022416280680471678028977637,265862475865002157194043504385235359209,380176407275923842260080016913644009504578146004178410,25962752089563983933327306921514476,206045106109543777467506061348937242094,32453915510862602248077773164025328,34401264537855543892709526683784691,42350324925871564904188193846433268,42674843479529991630971349867009525,41701287818554711450621881805280758,42025806372213138177405037825857015,41701525532058245126122195164403192,42837340469862738669863241236420089,42999599746691952033254819246708218,43486615319706200879726026239841787,662483960330427103120536865548331472622839673774162786231154575605828777002277935006078689013644616717563730428270076,687110214203173652628211265610921231251014510818203690398622258983482353109463691638212605422947688993067872922211837,677259712654075032825141505585885327799744576000587328731635185632420922666589388985359038859226460082866215924635134,674797087266800384436259775787044473882028037798432146747743344521125354157739714457994945859451167810690270950954495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 83383161585016659245305292320830208211517186752357939331828069379020714929434152330837920847627114745340817820961962876702028464509349252731336506011465543252586180955752206159338681369575872233135019804205027105108107752307154902609978567642247178080358291893754990044818867042751997655946027256705318975930972851952378333289204639625544246095731434984554157838974703916825313340812330198091876579703314208567441958777089638823644796629661880976058309306234950673635469908570930210101484880893842227973920176653476298626552393665898275857776544125440956592642589795792824082763777688271417223470052790193143568466751927073937700248242029665181894021377463784137227286167393958511640805557128944612882054634022883113745408883258003516520401120934302385415310372069929067642081602769616764844538447782681030915907366007092882622223518607073976939864214907947668502431754375729062669950682140438057424403554512622520348726187469628904426830029832336669741426219045564564252167247305972752789039046190883130872782763785590129639471714824604932945377563148131340899540163594370597973582127553664786567569875430483878499110708016288300359549686568405041812922218182286839771236670046241695394742015164066396531836696844831488261854537012049044708106828086568815095736010200331362688060018463657003979009656642751194139792250094918246646089499366960569267108993108122065431154098518006791517265853018269526295541573362739121494894991475056735780681905742833735757224618406355478466211229911130418403207424190420957791723000453946795024233592738738672393235774216504447556663469256954701239903609492651688943154097308184023733413166170618722113760590304176527116060576025298154171319958188987948988401746647368046593630052093001277591554319689462507357282412709454853621605188965763228140433253961540859580715680287030319201935549878381882953335707743218988611599646882350284477608477203080494735916885378030773703651788360279490582392283446981311021634714337194145276660420566671811408977326884140748100177626023373945443385961239293199457726205957297743114785355638111035248424226791721082468794069289191997527892002768497303649430780008004179579617597972801930390114030655746842219753129608304857586396664696844949052601312996975942416452912452278979830697026177977691975257163481641513183270118947032958238557722192450336566857490205367694548905512530653249615399721703172214286582085219250140315809890763104615877916751420186329204610951091809109598699474234470906244103431065077564041836068193517719390229867890372536072667301640483714211988020409716371574469256759525492536359945050028730355665788864442410301207080338186088716749372110437537633912980222991522009313314690537476817874645842824828005833536250447358584902519898033967823021816243179126223785100977087514913210777737859526321021450880668380703811127373941877272872823213123980883644800598106722741175144599614110864593088222784130818824764981415317035173803639339381592821786895619376862194760898322162641136202294172438178143222308892793547829261417421597172730006909805237264311042353942134358837386581484215774269110446681130374879115096991684782022498965010148468130779830641408786793130223632002570789372226431524444709061451973922443862887185168947218769169462977560077041310346647302430591757190978359289228434991455803754422586839504358373234741103344974462401781187354)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [679722338041349694337794655799562425607663005207240327581236881196656069379176865784421729141311782265791099449742848,45434994447018386152554990564087301,138791065094,138791327239,138790016520,138790278665,138790802954,138791851531,41944676733798531495709248820712972,41944914447302065171209562179835405,139867362830,139863954960,139865527825,139866314258,42269195287456958222492404841289235,145237448212,145236661781,145238758934,666177898411339085546688025557719936417065899330768921856274728112476813418355798500898776475040077558889351802361367,666177898411339092108573735765138058362166844833017830289129655338946602520224699636748075116195092514263821078074904,146312369691,146312435228,140937827869,140939400734,42593713841115384949275560861865503,142011307552,142013142561,142014453282,42918232394773811676058716882441763,143087670820,143085311525,143086884390,143085049383,143084983848,143085180457,143086753322,143087539755,43242988661935772078342186262140460,144159053357,144158791214,144158922287,144160101936,144160364081,147385390642,147384997427,147386570292,147385914933,147384342071,147387094584,148458673721,148457952826,148458739259,148459918909,680953650734987015251292665595273791593970801557193464356755338139068959082667252480179126320621920924191837298726464,44867086978116139380684467528078913,149533922883,150607009350,150605436487,150605960776,690804152284085635054362425620309695045240736374809826023742411490130389525541555133032692884343149834393494296303177,690804152284085641616248135827727816990341681877058734456597338716600178627410456268881991525498164789767963572016714,42269848960903835281478738002482763,44217594224227918884573400583509581,44542112777886345611356556604085838,44866631331544772338139712624662095,45191149885203199064922868645238352,44866651141003547727387346268788305,44217990394058842542234905365321299,44867027501375695995801217406473812,156864157677295512735930502871948924501,45435014256477161523720047385777750,162184964378319169525131781437084079703,45110515512277215038283743703012952,25963197756440607443559670334101081,3644646608061341711345616721501,29857420399139886651724736125900382,3644646609242095408873055229535,32291636424574613711617968346076768,3169281252668908119266956416609,3169281252668872081673844430434,4437086614293784211702045218403,4437010451524426632295009490532,4437086614293820249297304688229,3723878398533908730527935632999,3723878398533872701730916669032,3723878398533908756916214699625,3763492480381300689683561191018,3723878398533908756920510715499,3644650234838872628229737813612,4417277155518394959670354581101,2674044787859293618926168249966,29856974740725743914825768683083376,4674732419752592854441660257905,2753282622960706511864854681202,2733473164185317259833700914803,4991683760158784831759117457012,4991683760158820860556136420981,3248480404358026903089242707574,3248480404358026903088705836663,3446574989898129970780940670584,5031297842006212819711761979001,4991675297235325671585865275002,4991683760158820886948710454907,4991683760158820886948711503485,215350837716757361802056450171237144190,4120135278462438790265752262271,4833217762395335503453115127424,4120135273887592216790255015554,3090043418600422826864725464707,4120135278462438794663798773380,4437086614293820240499064182405,4437086614293820249297305212550,3644650234838908665829293299336,3248480404358026903089244673674,3248461060364195340917863093899,3248480403177309174984658392716,3248480404357900795702069696141,4496476307207441694694159095438,41216362206317068411627154429089423,28559851265248772635984480359683728,25962603507745050016945417319618193,3644649025913053013600563107474,3169272794910591342927906903699,29856964829951874714095794441852564,30506011848043778176238358955202197,40891873368057206489992163032307350,1269232338501753784280145374108639786889889920920589980,30506011848043777960030392737830557,1341088527779806517131733431260576619854252772232009380,666177898411339087460932943980727832860540859808926856505505704673431488097987011929505317702566214687953138168731302,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104305,3000315644417998617327262469111312870034865067024183802643523655936271968633519140087042357312812151222529160896176736378986178909877,5527937738889628749303754228041500024277541553320109568420736214612736642602612029588490910805807474240423474182291035831,7602057936872654852432700430013319804888357645171176871611,354247131342993247830427383323773179581,10397353766926487480998811641429915613153896161169963751102,265862395022569459364706811967606888129,29856974723800339718400574065514179,305740289611161948329642283204863235781,305740289611161949215212099532488087239,3479275619725248328983523385117586881175983817,244591987919657472651178308204752180939,212690516020836410021178806148493481676,353584951541336113086410922290035365582,30506011848043777960030392469329616,25962752094399687247816819930994387,3961659608259324773984574412500,20742951290460547221109877502813891109347739007554762637103832925877055977029224979696995061612561736633416312057426027321045,233962301564954213651349218352329397974,372204367015233805325378681560091399896,311059148824479106846165886140378912474,690804152284085635054362425620309695045240737147859344985142643568442590905588357855656696969950853325457731325368028,2068999877609126981555367684919829447743197,204715715834672574343773432228915320542,174443973988401363246565036099699655027577094983116954663274223327,40891873368057206489992157663500000,41216391921715633288841700593538786,34238985495089327422093531833013988,37159860451945310204367207345002214,11280538137644487117459915507465246349910508161107757504231,20742931116633374997440643212521081208933831391267974726023996384730819824763092677655203829274693716244238098531199014246121,680953650734987015251292665595273791593970802330242983318155570217381160462714055202803130406229624415256074327791339,285803329859305104825625751834766808812,1341090720299871455868478214488672755377476238050760431,233962301564951795799655930503409702641,508662046370419850483919618380888619473175203156350348838675561419899393148412185894847184077643523311519218558809640454820973063007040444996461430902289931307082422005,233962301564954213651331188558778078966,32453905642403350847595833979311867,372203474559489802933572223882201470717,265862476172013705378482625205320029950,212690516020761455292179093841878456063,751327671079381300143742187551609514912241527158019840,287035379276939263418431978827864874772581129470784683775655655533909009623293550882861689192283554823611423476469020399165871875,29856974723799896564089489206974213,281815159173344405303593612030386640646,383601937152499370765384421409387841644827254040018607056572228646055319213836,5031294214637899650934769096462,20908427107843421683015320006043674894879451846308322933108264762615866414941844016327783178729935812710282855139331778123537,37484250253795169763518807280129811,20991059103942202702808986209395569813312228034336093781377049727237857423088253302553348806740789704613401637989126896719637,353595011675925481313622101479824365334,265862395022569459364706778965074810649,30830500677841897104197927283627803,882052314252975424582828020148779294509646996584400318874365531934,36348613616830967308897256181634848,212690516020829156466243086382749718305,1644360053834124907878527572519464380864291,25962752021863252519134941309998885,212690516020836418285482280756957943590,337644682622688423272516633379289798439,36348613611995263976402144514283305,3248480403915305045320213468971,348928272010818129802198241841128773421,204715715527663444600999124053932513070,5476929649892202222477537253167,156864157617870762744337563727712851760,2703965711783543760327469995827,397739251164516792961963830,233962301535226727747097546739365713719,245263012109722632767888566563999061818,2814859607507293618933214021940750292457275,446096283949101959950210878,4446986516095056019600655914817,311059148814575586827084950650304993091,26611551472501694385977413647636293,8438462950027488275032746026440519,11683460271360928952060639893886794,3258562849383394123482277648205,7963589436819726333558393326795937941632974880172459064776703872840198336713042193717245646166584306624993102,52093929536524157818706,244591987919657471765212080543328802643,666200444860492176052186246149653114674254455540093404658220563661571916351228756363882398615363988256236818854418260,138253991962742876746046859520825104214,2814898825899734948486219871193763530479447,244588336937369965121498335071832545113,26449272401930184010181749831210842,236968727547448260767086522290024252662352056466834517009813837663,2505891692298831159309897930593,2505891692298831159309896882019,28559851264039846780347651235780453,233962301555014424824607943530302183272,289791500574969112473386972039515608937,446104400660633770826766186,29938074632308680851132003371259758,343615741612568149783125404800753407856,180791640716103037802978328794078910322,249905249059174629048298761330619094900,269408099157023010857464874322448136472502234062624630,337644682622696886934710375181049501559,3836087548218650282393803440915119821295818619,25962128096455789640779783964759933,36347989618887069809970807240136575,40891873363220765341772897511544704,40891873368057206489989958640244611,86751195273686810335381136297163641685415903739205366312457012602090376139852901841706800849703822355034804513386505053204332471499772410148684916955040,3044678359523931660006219341244870518856357736167840523819287704290604663619621193034085332749267921170652886496640429699300558215076,371664838809094621281394781496387306872061366926020408527366832434553503271511200189116286509878197001559067890557294225385428905,289786957275600186021736869247859726251,36348583901434321181318742463748013,29856964834787577434037588602558384,3644650234838908665820970751922,29856945013238510993142506262534069,30506011845625926320801133582129079,107069113233770075964654000251119853755270839671903934306424763,354244615769565360657607717522465986493,107069113233770075964654000251119853755270839671919328006084542,36348613544293647100473243922864064,20742921026024046628534289468901046759455958192220388592436423078374851443351590280831292142420458867051388420816015498254274,29856974738307892383735682780534724,29856964832369726425382651124258758,29856964829951874786206165037914055,305742967166545125882749791263095396297,353584464743682867896637870471059150795,353584951580955029456525739244800513998,353584951561122601090581810463697344464,25962752089563983933305310782461905,206045106198746787804854419809362548691,186104251956814728986137381747525162964,269408099157033899893044085076450046244453651451058134,22717804197571231167230731606038488,305741506674584039602324779197553579994,200728924837970407902619165202551576539,34401264526974473574346300805322716,29856974740725743986867969826723805,350936555684355638941192705867319154655,25962742176372263093350481607530464,29856974740725743986942745207379937,41216391921714895004714603023603682,4437086614293820233901189404643,354245183993957794326849152608494524389,180789044280397931634582743388680099815,186104251976621769467129513556234737641,24502874167286566609022247913330667,29856964829951874786153388748281836,25962742176372263093370273354127341,37321971167507476194809173950994415,1341088528850547207576482719799430839476078809672062962,40891873368057206742191543141799924,2308629782568744379888528384419723834824693,289791500574969112473224703885473126391,171281835018764403150128943582186518957165247390017354237448032418393064844744892501843705997849366157662754407708658188601628664,281816538684202956582497904731738085369,10691527065739337668168565762784531091430911583823256098811,281811994919364948582176132473665361917,305742967008074293301465654005875480575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 40760618274094490196473626567993422402725647755967168282124051216158854598128782979281705059519320881065855989728530766422306479197605663983392186753006892491920533228477531978997182958325433043139828909572036598365594117968492771389131071468907353506553030137153312918904405212418105796552933592440953024219068998948158499208465755594311927766404637216135150414135164043656633271320537590370296853017465324333435532190912438525579784762564625332476305552490323114542603866844998794021059200502440309258712728187079307227851032301285095675498417948032244974722906735258873697530167271757483640481243891231965254257367854136913734424324814322987826720245644386129814596399965734037689786028588979019618949342174636606467969259467377310031315204995987731838135299604969215758850306714961525121008245020682560942992645931666861535167637079076500723115882847636878978514509769840985825123917228778654568054851284133800779050259351271499073885106810631393395918450617598395144153690127470480275729994116310419156680406752904862455764323968119936166790528357286915734712295975063481752940338907945956209517272576053938706032369532459444657780916195685731263671587364629786991582196086767744251123481000082126955659081342779990109939579572023002212668808280476548217917604548339269280056878294303827219155328500684892272107651821326748094491417445636995932376128594490680243460318313954212250225514277402309187839490558440931223447146095344015381165175196583936811419473742532957354948097512407206576424227783322005851840418766408451503749239460376159077215701125984398089811030997468271160879480046243521612886152085342313697237614476154480169768619956410634749998549764251910237237349788957269270767202522001719679502988741955467213600090523457534160965190546584684832232522868368587022320302957561819988750360687103520925583540602371606410786836772986762315507464046386506489227124478446266570127955139711290670554156960093066471467437459345430184049209269182801704221322192744540511622883409756108345996554155419162564165553248199156988516505961839248550308813946442715889881693124746166374867287986731962007355145874558239377839151394459886415323062130362474181811396915797182389326338975574765284278979949421939679468505055277459795069261322125976242104639722743786315235539889483558010924126874238495423540951445796657527705443816996567928467483574428095985695895785885915014255739350946497819146296743139343046709723349637950986389049482433973509219886925840381400134166379575734814180437199206485523413070539037922352218793529007539237631301082118268657074618135133605056480210311753338026343619050673802082499175549281373376024209772730475583707677651081418292499947367603792961459449231356732459831091459333585092089761252331231420853577796090841721219950608389776922170295453041539295840521073083405905891456602861422093650196221634287645124876618728407735829854532226363523356402151552676829526041968212337404673654520933850664016544905359459961024144133880388788568842532525830295880315415394730446358228440251752806824511225967048218997777064685367868545238440957972914585917510308819698902070071019072473869780723447467599931844988660705498618765053414204412317562155670854024738691733634499235549045879050634082844703599292374872398223698444992807351557634036320072150245111323497630672794804680992571137000157119925547715764467446720616357376949494310322402477545325800833858748744458330450992007573438376071823099085138212805279375642118201044283894330565293871919678355336917115035904688637730554564442287518982938892195989609535836819699437624220642831014660248708866977708317431546671171785392368896057892172781667416576881553194356713916969508141987876553639925496644806847511543017064294011844558445552337845949125188450975660076714806837850145794079037708652878565126521817046896037139349226773547749798538419625595112255560268766394374400713221325749231747631612091024569358322041187564362565109702671177444465119691307661802402310102326837341597414017118335884761114640621151819688697389027289661961986696159868825776567060036765919890006695493729553046938514379590129685297510612017301887126361622)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34401432877147376757435356195067910,354245183993957793293813470082250151944,186104252075673897719044521743305938953,41468604950067456088104,25962128092829455029901055595911210,233962301564917944991317048532981880876,10691527065739337668168565762784534715551985237901076338738,34753762646364741039114850480757334979790463165146318688589880,162184233775764140360870569237741705274,25962752021862366931282220647487567,29856964820279139865504664390113366,29856964820280025435358374872520791,4437082995780556760637812775004,186104251986539796891247931305524664511,29856964829951874587979611712690452,1916619174420104949667318487802591889070357,29857420400348812579478538015906070,30506011848043777960030392468412695,2430960849251397400700777891566217050720953345262161787882689596080808205312170272,206045106109543777467506034965490145569,30506011845625926320768148233296162,311059554472671179879322269063951554851,307070978049380678980864491054208325926,233962301564954213651331188547771996457,233962301564951795799655915099240569130,180786691055409991231495137509729638699,36348613544294975410161736666749229,2901971893276794588750624522022908462209326,28559851261621995177147189905332528,26286993318060046896767398479763761,233962301564954213651349202946281675060,4991683760158820860555331115318,904040344814216246511890287541567807235314452946590007,2308629781919647840565619933301245562067260,134472424053356799471116692638978624781721787177282,29856974723800044570442618959862083,25962603507745050016945417319389508,119857585710319015125355296985217002404918193133893,3644646608061341673967591004486,30830530399281401352353118770600269,169927248626021776299585706699866392875082746753389715974117825307158869030541093929950392909009625475423655028072347171314309454,265862475835275876673440246468148992336,212690516020761455144461021662589786449,212690516010915964745421159140854602069,2341300881452504015382672551962631566989654,25151990551133297450350774944733529,69453588510942876964731904773824617957370345995185782015340292651873323727061917665651657030680811873,2003795266946496588838275863450103894022503,351586728002387962581041538487933835625,3248491284690277327364642052459,30505942506474107620828778805762414,5568285393234736696017127798230058908603477301665848365439978354547764470135387815438755613125688447419783518373474834800,218001829662727834746766376423557011825,3061200655073689284680834175864420827668024657668578443100176179699586025536398333574066249163159460298384107839486364905575140137332,200727545178482882498184913062997465461,5568285393234736696017127965104047084813943206333066185808715267058684261696625173254579119450809627856609461244365216119,85178064444127090759227918082405688099050111331610770401401209,29856964820279730287415812124350842,186104251986504738041974677508349729147,233962301564954213651421278147269630332,343610791803286033674377261040223230334,186104251956814728838563429157848750463,199140794345482287699605245233434311203093951682946,23059329904700641910780984190823566856069159300,4640293041143805107194849520986255638499200462434131857877270912234460791880085122058502988413435673725500506162440804748,265862476172035466043487901105787509135,4536115777825355249546074102160,54455112777958980426129,19148456740462739592814643741038994,1426203646406363384273394833811,21905774902143333542426947486849428,21905774882800077508576728058010005,23853123972656866553195402505591190,36835133924361464071286379633547671,36672854840491326993900825301064088,3644650234838854561045811730841,25963197755239945819331059543710106,4437010451524300507314308258204,3644649027684030448490648082845,4437086614293658086721343986078,3644646608061449813135206029727,36672854840491326993900826643241376,5159836853209985630387390552481,32453915507237153225034192329906594,5506654725619777226352996063651,5476886125610784634690838174116,32453905642403350847595833983244709,5546266388730122256313482353062,5397655544949697129464526444967,5516497788721093635854842370472,5437269626206829298261298420137,5476883707463961467058070395306,5159816296010221388152397011371,32453905642403350847562831451167148,4991680133381109777699910097325,305742966998171982208312261200453179822,29856974740725743968868964479965615,29856964829951874786153388479781296,29856974740725743986867969558223281,28559851264042208053658877703494066,3723877189607998975727633209779,3723877189607836898917606005172,29856964820279730161315023095765429,19797969284462789248673313161943478,2532096083573410033866445297473028485285513253641602577255624458265965510156217814243802304879773273552008529212524829111,2532098546198797268201889343605211317058998294249248281714575259498718096375626174003166373569062715885541090986951809464,30506011848043777959997407119579577,265862476172011286936547585587996531130,2003795266946496588841817638312256127670715,163707095806951563424863613256323665909027014187454,5578372306821013642380339146099959378148855416436639270713442619442086333441266347341536496214490053326662841575961369023,370973787425720514550983471158140724011631685803492022823048778741114004009726236675484543218398847237091716809348375078364092864,373681720590049961508890890608449808064944416219308894693768598156075832779870135652800191746626213620645688039278609823569123777,366249468312743971841706844373939559326352797784948277383406252406191583286251547734948504764179904268263830340532411068382812610,163707363317855402327695093332853109212567240612291,35038498446891999929007809915510848971262344906101645968707965762010458270863443335979574343324408895468318945466774185941445,107672401642208914133645998553317784974322143137744179550034374,22342708099565453941660230187277626966688967790334975346315609527747438242948569995719,48552154674371923909065,978837084900182207685438094954512023443693435543231853510944600177497535668869362397075378877459008166346,55635704398676391729611,330041766593454182076881356,44867007741484650152229848714680781,28559851247114885305709853414300110,5538237673179725129625123463513158759057865348638523952238995365421174685411935058054923253359237969423529419080275696079,45369243018685753047558953482247479623878560803617518296020965959293084070274992751114603146693830881940011823947595414346192,13069576964273974769410437655799813804353867091960876079569,13069576964273974769410437655799813804353867107354575739346,7579655139606035977189673604878864020376545885025236393905173799042956263782513289671279036098662221497196603834143745708736220923628112274986313513344606247379,212690516010896621932307325074059074004,1053717844979177208324426795761812552790788022872185301,128627666623434717813040380341575231875032212707798,117320227287,25962752096817538832985289760184793,2373971973440353332822661843203198518172123,388070205934956382462777822,101212264927,29856905399157844589200000361732578,30506011840789337598651277476895204,23730502934944557286605604975824532982838630895,3061339428487467964751685911931587356268846070713415242101559243293254639355293383368702640234047708552099355956590105164181191891455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8013654473303810571743870595765458663084320828018325100559306169611920761664770574491643200134947613979340628690477776642477413761216080527767976775284738950674014130653043756435808321853523231340680419325049719588501062415017944250523335143907313950388529321119915901018884017128715416806485409188613807955516520755529889012754879776425563874725543603209899439924048841856197249412184319448749278080768697948219253996722058284289951491124281609865369445219583919521891553499896675561017039163772619835719192723975159436004847370008013615081793672718939743581563563209122532806601480097558791411669871420285262058161650917388814561849343074396085876696881560517808565768376091205537171916089184313048125261406670864067832312423622795329941589895675578152293131316117443590841257263198058614258102598697417043681854749074851895072905761307501950685767026287392088015046727708179616182957648905477592620803890732356526098151407893980898309795631497066893592368024362361657698982881828136147787675135589634791334274947312731904885101763378985860860455222989806173103027168797535874399470559138591792873879196883761337711996553268365611228543897452446760061061795844832131855304435546928664067596602651542062353923534954961102097141633867097981196746569930513630655170804496243200592051771984912817101506912582894990115858966304271761122684126825521065393377935548775492608904299047204213536815834951082338466022790289682381691842161030768395962530582317503716906454499064229346316192900152663761268779434607296749338075665603678412732341401147582455410431856166695615168631989306264039318783554378092086008319248537910351081557750246913279800309571762048877587067427209314343861625177910732595754914305203401354405262896658813145453130125728870813012303808277839529572529436530913771981933775625765219883216249577190548811349699474438998311300072461052070204546172701015701038216633712262992935512533248587784387326036393252206530681772377037652789872979574563946658430184829571890439023714811365681511359683430849240581520026303011978757114566166913323685037653789064938639397259302893306527094022529010355492469886630365376355002639716565918690512954521122755206470246249557551986593379037940754120933399472440004518215672851903200960874203490139792817280817643616572552800053534488195096915269967366061889217241234479279738445173807399221061033279541336171468057468423292706764656242765713674570683897399154697346505641458791110038297094340205363465184984338376760808860380578875161038410243070254048512737385100840041462761954860919461425048339928270355290021955651261625822402873525154108048796885050755646595155271168125291264822562652102012691169827446623517806809260660459089806451061799073855263656634928527284286177276996264687542574806257656382243807024585091698747702778760497981959123414232872299322481644778473687527664412283436022190348639937417288379315308421232821428884763727766765979069734315764291692003862135533451924424460331021196203392585895389337268232590074475072904005865286343261845391146472433670672515733315746813655595698951654152741775455920724443523783946728214184129194677973534853582807385074530389788082653090786381572243053114949102159848523013912653351642128102904834767217210890017138036518097743043865969508780096788218354038833313827350942475151934409721111921870823419255583354701411561604074340809934371777662494672327486031964785227701399195357185752936746245045783903178004545029372112907622272081337700)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [354245021734680964080414049705878723084,5279133646005376947520297605648,4660955911744164777845528962621622846565842116518630919457634588497583593866943994697715978157926466931759644,186104251986503528821133269484504783389,186104252313359593744520944820638882335,23670242534646443074498750620615684667407687182513892094236820950907781039047518749129226229208562929773029920296107370539108371666147883,30505982130226771309921205776718381,281815159450642974103518793608595773998,1481023850745346749501718801246537436633661,194750936535881156862761511874672274102826211318337,1595404420911676969007388216165292910117578776242133582,2703749302401941072917420939857,5124467356060831217446375739004618906636793456691633075198492273771154035446542257381617149807521337026223953934874155602,25962682755250377395092883033856595,4660951425692828062377719584587933953513847194613930807563237640044530426038492614710531058696570786050841172,15745153757304405338360521699106585456322648672,244591987919657472651088220817162934895,568963797081644037153426157610486720695726825759635398349294572402374608102449048339138648473594899831408,38095902499772320400435890937082759846305029186967445767756020525037699751163224072459020975484377890490528998189644342467187,4660951425692828078669034162899724777239858859661433199719507722004416763265005509983819474230180741579381364,2896563935017990779398043879188531699063415,186104252313359596696414343177611483778,186104251986504738042100789293032381059,4660955911744164777845527080594433639662186570011036563027934896688165449381740093193376023565137313458658016,568964344695373356694775091615106657607424253192865554980951294107592669690524443183978704958848810195681,566442021587249914324365326574220113010169577813081622886728757333049384903425424119675910917428740102660171963144930,4640293040842916436765880292862664949404938306625184907481659543255383076198689675644863873402191390234795829949068581603,4660951425692828103118440386220816065466978181513073171078693362620816001278804589816356205207486410581449444,4660951427880178972664120866598291421911533128715396214261075203804540381625528749109191093590148975786302181,568963797081644037153426157610486720641793768388875549111623302474874887951134897607132434872480890460902,4640293040842916436765880292862667933344356765345037839775148424180423678935594459731168516186052749191777905149321779943,568963797415412404258473566188258584846478839780589393918025739259015537243974408224686565375732663556840,568963797415436848690189580021293806194739752318522011538749730494023170929366660800283725416206864325353,4660951426239740929071887416011656498567546043761417102349600959860048196437950312129698017355248898217712362,4660951426239740929079845498486956179102048600790292536721973617938714190846546548856191282110035817295616747,4640293040842916436765880059239085879494816503389538727480385889509616546176697746773492660630770241934217746387843521260,2562258202162231006438951195063884792035512885269195434604044059006305045590220340563709476139266507911877895924165213418584071576301,4035078225666132097441039549075288138540652834252476466160023297238154385256068710216792085142509731077378057710300404462,566442021587249914324365326571235748632890683581915065765555714647685819972145295159512853222105152735272583070587631,625545030918591371707829501930849776040541403167749648828628887539674728699620923876339434600735502978743810190842608,4035078225666132097441039549075288138540615778069270249152611062787049432559835250507053006715025987286429240382772583153,20991079307321330934409220791241898549799185102763606835293521317922287327967287424785064533583585414570955770367306050411250,4035078225666132097441039549075288138540652834252476466151794970884416574265861632410136789000540248133440011172499790579,7579655139606110938787199273093020270394912662465519571982937730592540472044721914320747145088303108933902659485502188189843697108951542227641756128772893022964,312791456391284432074672792557767045720009622490796805428700611951652486878094235004655612002839193166387358076082933,316820165094413291542449246999651425679913009885908616678777350666632870857205604817760438524799422099987649162804158455783463670,22478465324012976558950354978088591181149820096464533055004272460329768800816170663511126910342825288414235358724041742588663,312791456391284432074672792557767045720009622490796805428700611951652486878094235004655394119346911971622881574623992,552897581993989050660190021736262855500098335000838757154062175008492663060284847504077890111768931780788696983378681,4640293041143805107194849721239119798592790166793017411846102504802747774410498102007031095224075873686377982777891068666,5124467356060831217445008707301629524184060642799684561845146542876845777673776150752610929183021727074209258199234747131,4640293040842898088776952372290577533393376397582722244166475812035634280505633351086747010627472654840838086810707008252,4640293040842916436765880292858590877452269334452648016104840786933280139411357803143591592503482627635269156536701786877,4660466868015507106100423069283646048029707888767891698404947889745072687021805159648252938965198513435490285089737251582,370973870077892906436802595395141538646937449100086668139492125624916933570332135741334499390347801486807788033678905205879577343,5497680695676460304425072205392900127724972947506786019689893038224854539586184913838536055396028217065433949002992294656,13069576964274287034289060568319288050555597470766064573217,1032591779732478683942609971683557998581327961940068271655512724661982578057696382188130099228370574351138,4660466868015507106100422568625009898774198739917150573292765267271817930514483778520816166548552744137036071421389937443,75439315748,281815159004974887521045105129060309798,30506001937268728167679700815878951,180786691213895330036846605238414875441,567672882920352884781927031553299138523888348053142724373588143259621335568803983907029911366011858495173859876117307,1481004571746467187767210688394810408147772,2902234423838251931440130062349815307672384,2902234423838578786295684908552753237826371,21905774922697433659117078279461700,4650376257635119592184855089337960760307000288350733143309539404432506469762310379218975137463529966369426932269590879058,567672882920352891343745979941141589958585350796810818927038580711912088532028062215965395388864144999614091154791266,1595471651057511637145781069908116348316134054427728739,1524566037222671689324767420516091495029605,758651725748791325146664880293657135686171127173535595190565313392,306416991667592347206962115403099970420,36562082837719438839531312526001995486586093212028161094687669,23772953751053621851310127175548314424260533174,231295732262874978063462158256239451078,1379900160577217420885563587347063531888481730488802253,850780496270947030184113091622970377538553910440664842034571484111,194765655289041067391732647235656595906516509367250,69296061313584868383603596394755789229784994466257307255296995698868362201657242691251593319349730108763541707734,29856974723800044570458016686971863,1481023845552534834158399017957915971820517,2510135429655475347069740035341286552411111,37402556055479675166302757453601778,567673334280887241798480661665839061097734826646466055371532319603914115194228945380013597001642071598078462968044534,312093780211824571569779128971909060417294430407532254906154062738115762455493815043449363348170999412587117330074422725941763064,171575370781904929391500961287461619750589425953196091021260590366254587883714413640592424108707687872695657325667578341570931449873268055034,107674068841694298553275986235659136227036132912703686298082303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 172975285215726120020704551917519791063304025127577922244667310681916036053859350469389631965919569031625917065990892346503343375967632023347159713216869097488975307154099111897419165567130404090743893300888341532785301351175671664300948037774940307275154578525275264384015738864129987537285374741359292728235995248129591319287115003293455881204736372569169950908772174124309096926481337666033333460454031413405064672361189662002164922213892912551228222384826019166381057419480228066648976148131311768557024813187700194992167210893091106070415079084380262778093412054185074753662838752090205063785216783645630399147277425417065738936361910089731541284642976736770830243446581138280496009748303943979690491207968173438515281679488847867329006176561042896655905767062489775916720003245334677567923681440286935080792377256946613135007880274768998336020411158775584203752062051197881206024936504954891391667358576915240675784219567604452584007171870905919417587151294944938824047544670802834232405471593907433065471030576076922908976866046118043813781108846890264286077936280714260977113723439200927936804665574414421229253876652052580742258666466613254629073622787541104541456555461327341484560594509749072663704931019403855066503277224108926824763620123848838251393427143455208961491266045513399654246461642059741739414276926581257103570289072666425663241021937095232097676337447863672351171166835554340369146976158856051179439769433850706573124781520980801414208976924481990265330330657335320893316667516591264609423347922661920310448759351890815825250721443111854756695195762602615917305112998816079179880736964349510934726861492029783093025544695703876632054749069178974109038718194364903237904648465655586546219261091264704491523579151770368027323608950860613455097114946620453224048532235642038633698422748327458488038523445622556887213690477082828904204300973458904634205005032057172454160177499837249244918874400288718336445735199478119558854565310113446735150324507012420918406547856031773182040842030658711384563077870073348844069886394434891808252032769860135452548599549692305397395106884238324400957014323850286617309764321743840207909739531311088520100393879679486760715606177734621058879638578164279619038975216287091907001560896858344764285530820440696096049380753625005361794583052599740520911251965284385764736820592499504254845542364475422569921930173138061295078078039679186372134434277647634560526677753376135005986199564178863337703734451619522430473245225271564056320659417945400162582736153389568918161609096744385062286540315092945324982536184240168417650484315159943372060941502282110809575088669064336774407064408956578384821759058725126146713726952190338424456668754473498672668801718156157318214501883962326208334826492572449738756833960737470844141175861139484685765796374499882537136174849768587259320178857374685380207542217564244622976521092215548366312325277867489198693362257461909586083713704569444668253621403016657294753046578401593097513400880611480564617802575635993796971374523155898925871045013937977221561512714475107218575024587297213204181382825038640932078261945742712047612941868467844)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233962301564954213651421284744609406068,3000315644417998617327262469111312870034856916890681977045621743364651590592421114158311594433086610696660309165855456868011234925685,42594090240179210680047847661018230,29856905399157844463046434237226103,1032591779732478683942609971683557998581327961940068295602217052328826892825072366244427376290825291013248,21905774902142890748511584419683457,4650379954429120031488510776487617203173595495495776821977050283491239931554077500050253285595644474066713548060562136204,186104251986515618374477320955604737168,30831689111159943445793493015239825,69296061313586235515602093584650996450844188212866628988773865379540837245409796437700825007523586892040698436763,1379929758037167167803693714003264038910376057765993648,13070501880338518999573702751218117539862747442581048761527,567673334280927558025460662100198209674962979615405526094165980313254905065166071896633681981711904940769381963635981,1032591779732478683942609971683557998581327961940068271651858881262227357624255479228078924152307150069189,69296061313584868383603596394755744762906531137233217792999653009818964079879543179877582016269132301523038084554,318464469542297522959594181481604959522011360368510951470588974145870416158195,4053726790345853811802441843047976384791582727754355259623453075976217742902148099170928911572110814970015409051233119495557962952444022874929867473647050327447661715758591]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10496943951678728299973240573362038939997168557517181331030007595207589040675832519181954407419604433259155618608072957661172514756797090099963466254950991095155406055601639966541953367457881950842992445689225531180116231419913227093859253622853846555930109688558037923407692357866014995493541812127897189748004361692653712025910923497576642539449219579850660678168834401684668007960446649591891245762500363891598348310800209545342195236153910091900323246507585509113430825586670535384713344285544338883181914643263005217685025602116061208712211973065724778646444375346181318522589258634935100452758070431748289739129079297394238962718960676868900491558751582428285350771534004054678359833287531020629913733097305921311522612715628986063833020399737437019377485577023697440699577638256918330974147223057960754771302293194415811639729702427889725733661079812967083624657952977617522127045032255866652755568014144358855838660069779378657071542478291371272008220249828246165474556321744730041199260796109088479056177682254154204462640130185625337760274787425500538342476233751607718349885940338650610921924141513358795188392032695484616851719947613168878425268084699544389553094131452247520222114375151263513381304007685861981316326139567898143190745411644266527896724462397333415774865767582422642614961468913826655177880816129878210101897287350293351858756814674487341252824217085069176712238133651656339913502920876878805578841170420686106518220386313010940812127394444702854077752019695695928228793494383217373443678252944589137629378993208346019398419335983614660699257103515888837661326810427126238320760975813033103883261272614503394599604337219794875296220074531437610598601607720342858935268054073750679083488415127266977105301658332482662607498486299317497348739655993736225650382068523442722034837721066840327427072563181229028668361579583379728083453374714797708333300223801552645180190537090041276529091511548297774726435642388647079750031911829599254436914079456765858765758083046032121992458700032901092731661476674164419737199837623087953230516928249992622818466867761296163566550756840218339994933955919722135689882568663555602113712144010021529618345431223018334103058904078335086927594345466488424348562352183310795005178346883871303927391599895444066251411872714726611204357403087411294007992638722429928169500518668335990535897221329537451748437932795730164897765345657408657270430134092487892349976615530174413261400811792002984723551024816571063775956167726857348606248584357176732248759098022624531987533960779169211862589704697342710705886964651463085278451261154933790097532967882639224344355989781578151232095255812170602494179433975936355619286605138218598414659182644633485465114981439496183742756594922248621259899066346628350550999272882464976373064574253160268732665693676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [212690516010915964745403122748622675547,366315296692171233885789800,186104251986525289929022537142123077225,20908427111537961100958983438376710231632673169550544392710014213894302401191555586316416812527261703661460183283851507900010,16815589504900396403865275542078612630493306481,312791155502564727900530669752987718748210135173907864068511971406880387178154044719879226943724373407317810537930355,312791155502564727900530669755971658166668855026840157557392896447483124082938131024522010805083330389393010791128692,312758637222158617627142438226301175334596194731629994458021479127679160882716840409374886544518286791784862630540296449756864118,38182514079275647854125131671300184869431568974269913798996961653569506872892620432775808134490398677305709928055,312791456391235156869959046207836906600070303006412228511473518771578598986580406887101048828207824989470639360417400,312791155484216738972610097665571707186301092711244548884780751658084694121829486603016452224988979449574672176356985,312791155502564727900530665678915766079237962637016487249755649303943599846281543447598328234961773880644398171135610,312791456391235156869758793343676813010365944120858259679880950484596068573600458358994238188007864111994023910153851,312791155337426107221360250320906121138177499600443406019953484532863499527258238076376401340682214324464545087725187,446097317110909466358947461,2562385144524194654672060542673943956892080188445965110722945499639445544169099644457834877057582446583459352559682166408,24989711411647997950219589423767179,312791155502564727900096748490489780145039184534710227773837472042455492856651410399675389282102603091537995910717068,19311052775673282159532403795107471,19311102310199963560172665677749906,626775892214944612896294695664994444557087105562552383621181361934700880748727489025333808861310176873457193087770259,218001829662727834746910491611632869012,40288013329350044786325,5124467356060831217446375739004622387535190497212092773840323085444584387618043947214344471824546237031281981752229338776,30506011848043778176170189234282138,44715231907040337174171,190364379786527528689797573576860951731489330011804,22717804193944601282339434295205538,18824324433768419273541641257098915,42269215117471162128203851665415844,446104105512724192085253797,10691527065739337668168565762784533509282550813081605512871,4991680133381109779898933354155,29856964834787577992538917440102061,289791500822561956476607513468725763758,29938094473203659080596152629403313,26043871829302538359198280382488243,47371563053654512606900,350926332983410195683655685715863609014,212690516020836410021160769756261555895,348932653486757012514218377358037032633,388068877769407265973051067,1005714021806315858212127402321333354781153181510047647929744469389063038123031293741645908796718293556927,353584464723875827563219733036420636355,2703769857682865580741826780869,186104251986539797038443574929431731911,30587597048392841823832122020241100,12533715784276891917858790458292788741501525714,330047521977629370054975192,2416733410593332912086616514265,25963197755236404044468907309571802,2009142084206316353665429595411869469875931,3644649027684030463883810873052,29856974723800044570442618154557151,3723878398533656487157964775136,5538024653227567818558397781771611296051986850374516905316728975922509779814554600558836788525776574570710826057268829921,23773307682602680281098817367513705334549094114,84415795537784845691319311970782191331,1547544265968238615454733195350015801673767667168812773,173312764309658772145058677517454393373120614568038019983577708336391767117096228682716523380605337760228050367438540325622226662,2060145019929749903983484870376,4415972265571236923769334239126186433024466665,112945662492494870578231111686435004402292283686006765536162655551206654144285976964081206848563069370791253059790576527975406529696297190534633194888938,296748150543383471765231676216579229824335124342558219860532805432042361822955,14604483842678171126063670352781038,38182514079275647854121057598922490377222308654068573070600859845822542170793881330862892148719518231744422715120,348930787247542048227791371861170953972,426761587546799704031469302,204715715834671364975213941032007900919,980554908393378670689491459834,21294430418506025786934206514259845263562551551954648928952059,216672439516622947743785463664003358460,44217594235110612588481478073163518,1165254444261573980250573286358040473247488,134831242798593198850035110392935510854925107666701,34235115510050872709683082677768326535890818171243958452378193939258253071,312791155484216738972376474083517857646039137212132254122246080850951935225116528927160896942481721889415910698098449,312791155337426096830383908007348490779031489105380388119412835543813995160488747070129382759334148345856996549959444,877157786054998457443349579475537218708819046928726010706394423063,2532098546198797268201889343605211317058998294249800475342211838902992466178638510078623809561125191891099055132076252952,5308436808983341904229223505689,11539962343645349041589140597046362461098746451746481518037755431148569694891759135463591865912778164008349716458117390170078491210522397,189999762744103641826122243552342881194195961356065,20991069220407744657391184927491391784889822545367209347716543531947131694917880239816100131962781313395826916327546272456483,38182532481019269939489576094230410291537080539971148266652834606456794929650791959148402904840257452713672023844,1408686809527020146678361412220015119907496638465867639905075225427281565168188621362329544008193535298955155596030344454516122951465,28559851377683301132772476497960746,28234342317245480720637465658564395,171958756330814237204924616744990415711824956589905543201534422330105115849103706977319072532001071049253650386232067275832270637,3383758004729846884457361172808915070625356036441126528785690409410379,186104251986525289929022521747618111308,30921872737681517312216408271469517117265674722441001374629289798364405583,13732542972362586809673598009838206413953821458638454595409,233962301535226727747097546726480322386,233962301535226727747025482535372627795,38182514079275646585744299207220317269934251474365280940827850248405475230914044717761187228276225959014862790609,824322313232179982837407617887274221880606901335722934850006033346742557948879346952871002481645085368286,4833243302400483134436842758154266842831481015167385301029532816894682557700935369012297234301687091073225430250689008081417349577614993836605111141129993166847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 56264623823295991111591077001596454928205699982410953545543348673200422108260338092900457430847727246292476057235129987646766762657352263339413104562098239452753133296805159486964477822434834686065719852984810708080524724028174450585492047195219266086404357613529486892449375642605466149230875308864165931832688177760442331149390845204209317900485674292990507698564037785062505929310963040808228494646889181464858851015809009946726410610447975996573272207628675456148329712351109776428037456173622123554055111633490332914217830138506261614858118133008434650765840164911223679989525765258665830811085320044466848493431377533762611850232166526241085905479477015451946974956342769504155908340727044419842205927844106395409654070925226157340808378856194746290801572681225248401327583491474163213422075367641370642526331015707284819929394396818338382456736843843154126554096534266780243723446669977262377518622975500158643073537255440527104413772429270378095186555274365504293873682273089138884320442708435453019289566336367246180165142524228831334554097479183420086530967049367687539019013663695222958847856331915841274238254981834266685443214952642744946190786765317878504060092740079519781359415296279717861943478196556593649367622355275986267759782152313072921081189451683046364550070025078293788437733508499415441970028522814863859512007136569668967944585045004210653338086631519064704140055871849350680348517943833506664415793045894865286709144848092738515944073424452286551393555127951274241431208418152869610516907633722652001189447148745306659465050632185881718154490443671655565756672594483967124522246141199674778493387533033311334553266440932088056339626532088696887577970097158155523223838153331497413725744436012581167415030789876441845950852405335506748732483792926628167497248824030560762129272531457271062892450841400551436408498986269919806647080329466362047176683069440092955974917377130684705724534420759798964595043714490155383308903120501984503022839727729349179056885838807169228792315332841606885422417507098744090681657499335293721475384732278770133291048943081759605802748338097446980132503876224520805903595741293428066728358591438676666882222511967959511417431609885597294748515252825919301618739013930475622476245944316128546158729644678425767387295956636400921608152908945994431069351924416497649123300683873590659951787604309739531669574575437571735323648653604320552899727711649231523801747963355389383017000908969468036897244620519310771713412219970521383161685857030410375753114453571936576855427153590934813704654024044285580781710509723111114365611433636513663312661197158083091137749380150520272797947558868287767694997915838529222034289797305746476076940528853704123104088366344476548890061228335459330438213487250660879804994386766013848889760346761690074246494174617351690973150318121695478854861844215420594354281936966516990872294497060026141413887172716926889855987361425808070289898612825685411171098890003466048315895399965737544143307099148095512886361336136219852016277771963720907160168480564499922711091037407375649298037926823001650983476707174490726548905485459889589533812294921069128922197079807993360330158236437370627747894726055364645055613553042327675753331974510463507001604308870403479704)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4660951425692827952361364649318886385490020908891488213968484318924258538477236422430333888641396474671898654,289791906777763158809924318839562706976,204715715527662235232439632857025093665,36348613611995264138558119378984995,233962301564954213651403263748224852004,11329566017580634615902195384389431163394223972782988271655,2177945404801116462586411520497713007829033,3248636355788757190252242935850,278644593320595867425281739901218278747926050733860478624069801983688388485164,25513157709174282682218376104739414928141933905928956340707378,26611719848063515574542745813033012,25962752060549764190503218990456886,290370052970161854091564477485846026588871671232438328,28502225811452361162832354720013255841776448675898,28559851264043978941098753941577788,20743072342043673846340804472648176606823888010715182481357797501220529438560690211494320986713619091464528743740618534133821,20446471474729963742188836355874881,244591987850332830451106925424691028034,244591987771101040273813874835413442627,25963197756447100751516811624718418,106265644211640581674403900863913020803055676171799866053337174,289791906470754029067150010664579899479,167497494776553424652923342283722235999,244591987919674398055266631612733235299,16414992837470811285772379234982570520812626021,1687921509980034690389809731712177905803366,353584464723875827563219691251489120359,233962301564954213651421275933482197099,29856964820279139865489271227326572,33055360824656954142236995986024760430924724453943462875030996691044060894497342088076759910509135833744170965821529488728173,6179758418111140156344716559268516533276503986045823754364,492563259969010265800908148080479509099196261971346465961012092625372245185510429094827876932747423634610650217554072,93547345355780407843591837894641211233893975105719,167493032161151197972607367118732042480,38182532481020910477718666741256384363062114603345199860559323053062190936392259004044983521743100971108289061162,1219569989232750953661528637532526936430944626443061151632414079491599225258546589528896566062795600280840083876993815847428203045685337501311280,1408686809527131102727810495789613550297821516002094710794264387647648376890742345682685398095770476900157963745852848953007794135419,233962301555033768375591555938642796924,2582562669392993099515263604117718174965097210661539818260818195512268291826969798503994816914823964704354225836779479531,86754841469889342726740534910946411664896083785805191483196050453038526150754312081635304230610844629739141065365433859058260160392858038456880910672366,2562386379444304767741111986705635070128229084767278925860739152490090904574310338382506897180898540158649612283450335742,2562386379444304767741659033014488938750852709537149257598749984418199371547425479367341524092669466873597203099018174975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1112129145150692840140043467707089615229000137017734781354109215248781455964188781960016419674745132868219832456251608939171349866170832530442297069823485637609944710772034856767079412118507851807129004444022851320028454439551546426659714460526178112091872393648649089242035464643467088544636856649906283069705780153727315107107443326202316161569411648424844618123893432074237664172257493227008205962187869263786447554842777375728037111713125156567131947435498007492937637190701368937144267185339693513059111929747160074462513987233246664219370980518694388531213717307404714204540406541231438914975041409759850844426320829006195836410181197993503665257129929947041320629203753133038087711409237829630389264620283274371062946798597746740938990143957712381802862673249665066800857196542729640468970063492837691715303894732413204063017657964056317521013251811340439638392269222386562024808321000646919624118225661992349923145968700987654787899708311363455794760707485839726958875498662490994676379136622846080653063830194850809406807144898992448986019839941041086950111647326038098660817067500835514889108517782039949159776598969786383814242026388631024815163622042669656520291924327057623262970549406774544636780765847689886941924653196494594301974817276433542803044435606761537513670457440660305276620880105653321531501722772882941205755627875400784416183587764956365553948509618232618649442987612197452609628346155567641284775204371667494995766803675348069490025446836662993995404875226447547297743185296219214907381082503227671140608334722424512525315399448019898308771622522213987217102639768268676436271845277935060478692867929913528936729854605911844732533418923990827452418833375181805573846937422737362894267367916934627819762987146308201900784235887341540415225324090654874331479949995182961398094356084054396430624804180217751569957451481893337360765755963545184862123026301867698979726442682140752332947601251663065163262356180234985401804517418042258866539079139640989287124205778343674962379293764245448664965430230433718271973833097239421419943040520308613414594346471993669896115361616589893660428333283594457821952123458093991994485152917023221432839689288658114790228754945088008762457151615901157218352339069528139842896252100385249297236638477857815677636566583069873541317786223970519034430105703051440214076284292861328737221081797890669435588639483937971381614176263526762841063859339143601662166259093404204227519650644485668134902933210024040678583512964093682994903600902086038487138187096635124235782887245886026336950241425610167809387360778379074125808464012495586981989013591559425037454513744841452237764847284023208453336719284951369691062577580149549885907831926348623461125788741616792572337616969956947638366907264321743538622735276321917554980615312569716971076384207652977928710284020185648547320602023865142609108203762059175854143494033940521928471634727746573280501683258824010540726338383383176)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26611640619901001400292555427685156,281816538654496022417107622021683225480,22068687892321207279888501615797131,29856964820278696837386727805330342,855727453299151705431290333532192108031511412372274419098173154218,568964071288992016604238326480333253604806005720162644489774762715782459517256730459438077641962995950507,20989985920076666954962185372831310534498178072199338862995525575109081565741149033968265101075499040864112639845524686243384541124338604,343615579333458902830439810956124038061,7358105798097152050015192456020361457543064634877261737813838442698643748899332925434542921975037738946241455,244591987919657471765212089342911488944,1922029796976808777469407530100312333362101,1486422505706690100470352123051400514085815,285804384990262908855224656473099805625,30830530399281401442425111318012858,3066859717077069657645126057128873955404029067718369381691719465291588267689462544510720545987829438737137083693674018865339586159547,13787050203374499789548969499193589607245458510785698585388155283521739591537563252291626276708713723285134632030747896871406950653068111937810834372,7358105798097152050015192456020361458316114153838661969892150644078690551621956929520150625466101975975306182,29856905399157844463046439606854600,23372122954732139745694154737533679766850249677,180786690887019920381739585985157637070,30506011840787566422932642013619152,40891873368057206489989964009055185,233962301555048275485372872900047578066,4529333293848207045754134202323941882310532925767231799484149482586997479796623744048426177399099010716797608141751690197,2674044787859239593324167930838,186104252075675110924526769274536338391,32359594575104810892237610817837604829026347796100426760298556798824499276823333544924,233962301564954213651331188545892688861,311059554472669970953502654434776851422,4991675297235325671585865573345,233962301535226727746971428355734250468,4660951425692827997183616523629003033364788262009319533715640785150213408718334929511848561257083239311451109,186104251956814728986173395150039131110,467937006114665464837167407030464556878438306627623846202008667261716562497263581550019857522946971976692085219763175,29856945013238511299404872841339880,625545030881890908347464339766325330200632287217717543847497418380440484979795229954907186566317761346813766939026409,233962301555033768375591555947501167594,15700944276184561211423935978098666178798724078,14767020451935110401819105741513712,25962752060549764136460023461880817,28502225811452361162832354720013255848373518443506,134472424053346829530912235396271729664673727685622,233962301535207383162880075824964314103,3169263123504034410500541162488,38633489352895716800067204283925012699195019542368905174132519802447084955859311220150660116973638080188611929081,89997162250748904958183224602756164322670172378936515253249019,139265745575068241147118248534888084135538508419922689563925350872733755455481980410504191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 466367044265847148748719382285330231307770828032605226514957136841253629049057725671613915084775266762117502447415582734465844214383073168251393559663928603791742851006504674820972078200806071671454259001442990899284983029289849107262714337570728396036708000888201561922932757400725290393093345328600934310190910262665681502674269338604139442127331990410689674310953448955198655751795794624188286998746764790010054529920151763016161779915127428604827869656019714858397439054174250073462466074818097182261878035535844343926663373469367777763136895327001822991953258340213276410956787840616468384841319386459289083707175956789172323137932944377654128291088564019234461308857448134292930501015480523086078616360114844769175561603629534831731487161719988536755724525329740680007048464097233540299812348954597868497839606729924108068235695486821281671436939265508237090890284308928239359129701005644547369683554087201534642761981739048693422807396595257790959763019560144813805687991291401260435754365233117974900607173387688423386406049243515636595305544636445474884799297709776429295656546970998954539192029393801781567925652848519273703043203841327009403858998957150515512522016538902166476168389580584311550281214472829872994046082095622462832379905540447524728921708531091120372951629930572835543681806233877273777589903231775030102807352564697766483116201662201451726125979372250794029357205231251412773806533034524836071961191625002207192962218016807760911042240489043980969619015223355049200557421517225729019023039152398620147136126083726561534891945547615978549847429215874378326511489195448888808844183711106937244591409905652184962868166670329087007626265756308129791500667772403391098398552492537250691997717462810593794993568196736614357360850846502724448028149811367016083905072389698970994097447205014620572608518892847828218821195447290147160549552465106953253010171973695298173107334023034437396007345514653209325505344710522170795141576894840141902149081119200195665236833873302645473430764207806078864597898024571050679641060971914992977664362179081590290870654358441529000620855354977057416801376723589916568309265013354061413596094266785047376222547364085830642082839361952713905100150656433932191888992718976120008764954906636895208932589118597175762437714623662076875882212074618914665624377844240973821832420726407838919057621361772257161957939869014934945154354789975272820279858240552826887688416726938450562074095419038801018088401304459929406047321481610671390712415539804348848147214817729967029737727771829897262790100752117874398491863947127014876414262331707980814889560558103071819837145533111056190712971024082108404493103380286626494472698626867423015648554742747203009702278082667111572222531205795882315456603340405079825664522296348177426664873085272891118993945599492952023415662482463993491019246624137267428798710041203120977223625699419233632040435758760222023623023376018492053390133240)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [568963797081644037153426157610486720682230396576919734610760082935145350716963592965596256287188551050286,1916619174338955504212083240022404497941551,233962301555014424824553915727936791600,180786691213895334169277583313072432243,1005714842826345033415920664316736667243868215973252501183417183117261390370910434899856846371566005626164,568963797415404254620048699393643865677545811504642168572702416068541306562021265522932554385292911551797,2874765256281948949407918106289586020099382,312791155337426096830383908004861692412475694289277531063836021520146426573287227001938975989848959333072341798331707,41979616403328617196265071716110793026398418427674088457705525887200043305918967045654915965449926605842602333107056378225980,34238985495089327422093532638324029,2836892236375098085187023115315679240299841,38182514128555773948878139951946593017066744265821837341407528486912330465112220351367449687556313206278483715394,30506001937267399876005604162708803,4660951425692828111269566956034058743809475986890020252760281778061779789560771228802637175932239586594497860,898206274181781256105370172854048029431314197642784470254544992542801028306383568363363789119681152001351,568963797081644037153426157610486720682230396576919734610760082951480233800830643986878707020920510326088,898206274181781256105370172854048029579602131834899595155424350367321783763912776366665105665067751417161,2743953286622677802606244504161204978167724880575339259900472553696720398646688035783197164439900086664357243966592230731,492563259969010265800941522876920883946106339284204847539790974059697588268585645716178226932361512482939728486835532,492563259969010265800908148080479509099200785431210483084177914903123762999012737878614839186936776118211255925318989,4991221952191477253302299694334951669894007646826756644987604074588879323719259905953325967823920679541122382,22478465324012976558950354978088591181150002221673179217104671159883533505713668389152288048422942645827648380989784614610255,33055360824656954142239235730800313032571849680514277317080224005017759636933968580565310882392124287515660021848226832426320,22478465324012976558950354978088591181150002221673179217104671159883533505713668389152288048422893125807192236823808527410514,22478465324012976558950354978088591181150002221673179217104671159883533505713668389152288048422942645827648380994183734863187,33055360824656954142181000726965505842765596873898253197488685928477871052279473834657419694667066466338553226735003667375444,33055360824656954142239242566159084914235443324017700473305864973177456408161661052138867892792585282195431255118729925731669,4035078225666132097441313789814340425305346081610220078161039181043918641166957711116839803281159718360121249369790981462,33055360824656954142239242566526236204538018456880042634327058578056011542746927190721377796733102549282291565685617943749975,40888090232352581659052439095991924079771710642804790435738452579032099419908177149569646328413558222195301393752,334955235183432348950957581074365842061489853585856843249569648732710749918609157645577705192671921103542766023058777,4035078225666132097441313789814340425305383137793978246141756842246253855564150786709818686785259778680382111407709201754,22478465324012976558950354978088591181150002221673179217104671159883533505713668389152288048422942645827648380989784346174812,34888101789465955160890588653888861,30493768945594740821242328087985940039069409002615089000931037802585703724453943457407933130279116932813495082947521458316638,45191318283739038639238790670099807,2532113323003378155070898983477560620950181635600294321277287090013752374186256505495834312774686205083615008400378799456,3479275619725248328994404160306048305324991841,3479275611749555806009808925782865945187951970,107074924672382841248675162690233555042119705486791691966162275,413056396939143254759166907727663842322703997195941664738213209446,21294430418506025786934206514259845258726553107556761010808167,34014232583082358616608751840467900200392389016911309017167114818950374760,67492380610018665993761392427736631913051593924942169481485941524593317609670822746711387548514466342726820537709,41216391921714895419078755432703342,2902226445225170931660717053682197175838066,91868740110239404289377684677075840445954142721835323762178408718643189313384327149500793326980925446549200448492463167259366889571110195632506813916616,8238815992433418513748693184088495809547859014237243329150583761096460292285964418071198906678828939620754900,552897131000367441662055155258295464927184024296743775081824060404075844706218652455938506255018429625328673421895131,4991683760158784831758849025501,36429713539848189993225188093339104,36429673882246341224712476596774370,5124467356060794516983015373870967415546869456658593707391445559880414117026787623253227278903178983944174635561710101987,552897581993989044645150387895875429848945613563803958957233995408862372742648318812540362662627137815164618843203046,1005714842826430590421446241582629587348960800619344208242664372614371880904666523843835012493495360398823,164070017731353652923225804405340846502917989049842,513269497599794364847364435302876117907443984180405663748995143184681703772906156515271165852613415715977975849596289817932333772820319310643251706334250945477615920639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1554765254041590510676073915495377591990353180222538339886529450008291841551311122828404545216601762405554256627844763441608469779735562879259068333639993357752216777146690707424950672164886337421961192233209831422126802965148342327341324993972681597820185615115390640054677930127039524128023066928214273426349281404584627539528141608142658973910515328768769638048352304629837166752791745262197298213066732706244153513710075852385078868407992942397341689666032081104577977032624697271276206273592172385578635054473357805741207339141039308311026767159837479239241054000538377495928893826528210397653872233300777042131413846798263407201697703942589740872390402607121162370620366044354070139229018578970385656491320906363122733303370622313797853275288190168949101747109409894954060061328035890559547939927992795767375898196449270679640614853086715918300806492939716475906525593531278137471820619402722086848884771760355221124637266000033461328191422855271280724688236216146728589744002655334468400174679641305605452434098122907511960318838713290658331107192923871289610018398588952242916905377871832618350361124568179366387427713057951401147744653876285347866122149813948687773571180256338672416972233654412660051057913524937936866035525315655095154756652135139830173165617018308855220320990188570410672518375523548454809248761235565964104501256148968186112176459527432661824606533390655781893992602372616683865191204093185166211853179278748700599376102493488311785253475780154118790385381574983402390125420416281506665936641181245763178074590392231385796285336323322029416689890609546164770268610674901079647445480995362794342771575774502567040697616243230817620331114138319001341182474232634198784075340394137006902656449524694429283473382267039705780237335854123584838957168216642258491543369504377719697318148344551726294376879905512357932379333317598438860766944281504378595454590612704148267024173348127339057298917544099028597053197886890359782638784148058116786545517181818997828062797100099152773414404878732803959094716232850707567440648770306233515494060781074066748534324872341814724277013546959100241576766004415630315948169353763187014711628542591138767958918502129850807742487484767546505169528235575175745617786709735175377833038239604413696568002597896414112876873494302321078455848574329538018517431860243434968303814597949211236072126550145024017081238792708683883636775713402807600963685728447565694495412091448316500191310534179560563351802004685979897858322065611325824355208831233712470333706507210899907950469860817926469369594872839118543325304705306191712841148788373545079834303402866930578889456779660388069758818891351576411632262338699538315676125478586985501753603113201211471871136290661731588599042037783434557560295273855516493819375786772830007345235869796019661864045347101919060154653753335235559121956112472091316792666748345199275712505316179790467793083756352118409078848921128139822727275419472286777465174061346563603130127230185372856207127262484436091052)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5416985386986079272367254584554947738704334392683715161854084778240750163625058803661540987171292763736678886829006628402,238974214209652683762388971289971900083508016223736025598867443220167312406908189806324493085642012051627969663166775845789476404,1005714842826345033416588523448302711126447633573882242327952119274470250523189015877831897787942985377748,46276480200464481555837233682667140568719109850461477576461087113373910590762102406810693694096050357492929084935331880478677,67492325561568291218512592194433990756908045599027421344819367703823568877601139658300317828578565385570951997398,25962752094399687247799226938992601,454392566466253114063178421377926171408137813249455228461787667909051533407776705284077863501515320825417009488570331,282171653020133718597769481031021459086505123229391333521022776460935350738196606545244846805199088595495923328510124555095970407547773475911907434615205192283292493936315701766143]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 258769647130015256241203944589872785128706925191333138254039804194035379948276385761751299469495591565813471820297280791226065657026761966144322634714520969893445538349914874278990770225129434411379888435817814830755514542449945028129429825917510511079138755035356843886163347440748101685144034547263331751778188707858419265708736709948720649090026667512152574359535077368701146740843724730886683404438233267312580275149095423214995913414889198766011636067066346010815170121528628563011824203712875749372878460266346101095079656745945966197898613452423800602012244444970031853409210757822873448834774066820196657078894189314871447608411864511218277218668929554776761088025442289166113872420030572402872264650015402428710349168390887955279798584911850990123843345394861568767265729073085648817398848468311938742046374761118720864480191711831483177566371959128728063550987254321429280457550551357108385817982856464450318598816562755063316160824197081972792213875283840917945550454063511336407100809003282326004686588481752525603986407506845826701456682788500146931208625909115745019513278122385051029623579753237480303390241470616691962492861894183409540440407652283320361018009640964612960718415572047807534410170411162240585465276467774060362062854824973373628487239368321134403059342949734118058043253741625541866915212392720520511815579092299477464565601483159780827490035698587915869983986738959978919408270593846185726766614020678018627428494757959015062215792567802465708464606514639922651022153749142500784951442241030704201390903628926808088076670407508376657072728139885322270143435610465559787863644758023108902126787478521927758352656325558758130638105671925490027445059970649111338916269321060697627673780891222832470565600992816820579986544854790695501849494786295311731790574305542567896787522028954638038977566945650473968555817998598420289003925971757129515934606392230763119081629177517994790934022057283570624517474068618816213296010454699694245614204060835412801000789730766772116354787163571589851349171348322510723835367413163933983509140634800431153065724037339278932076820053851924151530008875875940047007008002484289508138713939077644762731554840345230857868357072177006844792221446156704535510691994101470297424275306720232691704949624559766109916281234756621408747532690865018618618807446392943519014219472796215821340646638068381935801980611871777922123085694457634190621275130829660809859849465758385033223311380183738511917890501958196899422844528056509685857326439737418823210857410984494753419467524493638775869593678534562792296702469229651553696069617208343716766039248364442698662041024674168164442678656318988215925299724682118668067210651940458364825589270113695998202762574613032303304366243257935514802142200984857891029337061234121)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [238974214209652683762388971289971900083508016223736025598867443220167312406908189806324493085642012051627969663166795636998776885,38182514128555773948878155369027630123334705116137763077441806566885580396611840365789852513305061353725788006675,5124467356060794516983015373842451895878313513052742433513436331138969128084944513551005315435198142508810755788058503444,30506011840787271275027462660729115,69909357602122643149091611983166756197031428137214626163501342,21905774932366479032794878293682463,1595471651815824086181754016966977393485680878293199136,28559851261624356414425221307574582,244597342921469385164833119061836999046,114009616956768081940358183704952290823501397633430,374358228701739630327121671153276326606835297717099245111674099077669163839757212046977030593309991689631779105325908032726608279,2562385144524194609876345680361151498001810918088141619763104554095822046935555597974188649847251780971694948103344990669,2582562669242246015755757593106571585205926717013560376775920695030515296634370658035490198695964499924604630456653162958,2582562669543299824812788263218919418926121285139799885990722587385137509619539585199886335722688716493174870866326038991,38483182627592176433738434211643422558512928151172515689614401068210959146127762589227425315265582751490668341712,2582562669543299824812788263206696207875214036492760187446075887059728229115724074707660834769364988422837388337767098833,2582562669242649678239881768884508277305434569029094446012803348033074129097450762430513369600661067347783333672913054162,2562387610757402067555719516641380258777876687912479873409491107890977410902453373659899660843733943744626924292860389843,35038548908552418394140950752470323973656956040726469203181104640756648854533883544865832477058717031372826285433488077334996,38182550829014212899740331122774297573243914300640814057783011750013645309235890978789809168964110878185858640341,315254232085284384550766817494763712714073685572223716469515367283368718438772122668917829208703701850240883085126102,87771913553172130671944342334469702105016795938381022554426319229406310505230074944120739964781701607,12721186190276467618128652135624038618374017100209315908378807435979547305021440323991786647185157198645483381086217231428634337230301673,186104251956814728986173456724032465386,222728102740866916630241876069288691634845129979768923636764018531302279642243008131832845102223558235417234290418031527431612916,504973835015275225385089119256719027178620369493645519289422815554264431194206266642869053049889720179187016245518602742318311329310186473423382623017497990103772015103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 38545343980114574175257492981244537865525466958270155601219833376099067501047261572724537417575229691121435432368079174463936219559041657884606218958524491732355012661106132938511298144795715012985730398689509919982241344251297875470218951776779861687683376796051674391981073588690993041628373344078175021543958466544965613201123585609130097097547979835443679114055599515683490210565003558570087263512080315272672766245000296933429239828247852159241787404049603632135467124723012110565802118451768984683468864848242770110888341154207645571952617984413997147043448669872545930756568574097931014826225338822028690479647254320546102002549829727954318800801962327129182362985803317294082444753904400087897336032487734831436650319299196353695515706432011076464455649396918430777485839914858490124083657297863327779672126774503108701047524509717583507198192200594506710139054951412640722975943655423502086033754872780589351052110384336673109384367736209261497802685744676363363767990961856382032854901549550921358049308978303048450216901726313756111859238214674027259018746758109011994712962911362498594811353646683250417851551637970249851212708343388109762230880005105784302230196393634909313342891325736971222915675270852165038151153261626782987233344633215306486796348150749449235295007278430623367336526514800451859799663092050001404617601011728218748469838829611857809225167329635628727009993888589083426130554523030809233334271400520419334328664902524524608841733708285179715844613364766455440425164487979738468912036402861813852746469953475574048562691551114536816138733179205789247532526276950239324669891137157303978797636137053652618111135400999893735907549731466564110662980588349751540613280783660614958353131075760203642191204606027506103955549982606672346883750569959071585272276911026230321896924251022583122932302708744068141513424706566049402941217363737915945158292942543702294277229959341057999645384356780394946038407602311828946401599679137658644212249601502965068244350634319316271191543542662481534946622455689312727938550294995298823535936818374300442341088779436971084706489227626151733470999613599861328587094478503547272553290594516079928196664545662498152743294578747500185412962695363661963955035750195908974007737091155069370097341054525725782444771230936241399389023034874999919926217397786687333061561905768056578712571315914856969947915487240495972978332626228682263647300905081336600754916374781379363932001652927904864845356990854980549114276998192302223344640205724666804953740072940589057452314757588410202476803556715036112654613505006748693496999628341324721211511085587182170572763647843488939431065066514794228081821736663494547188611493300182046128357899079556150825436075210471065490194813413375383457267109167417402004125712073842961875806462676368070500479217948813552444884756791208263940714775938482389001324921133887885695016)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [281815159004974888111431009471082801720,373681555326057764698109640489188024154337054120912363560992620785152942130101911525193935649769044207175061387407930046866893519,41649088418933492823397158350245163660846956647984068816208418239298448625082258143274105982964327148887051143234951686761168,38182514128550852534496689635305659763467535213195966990603176398866605174628626801492530442575614170901581507307,89959164277955142596316844561587323470369965369274234990852089835816263504429450867344253141804755850,367550364733101961323340660517142539147,360820050377071305521206000866572258144673101942775756598753608051893152962099646670978219035132174180619131167745114937908898700,4660951425692827980883847389589842954668101612764081911188224610191928249227768047719408242330542943552777101,38182514119591873565866954232614966958617404223420449029704513829201666888611060015846261275643231138681370815374,697767858859940210727222481934636820011603741225448499563713538973,233962301555048275485372888293210631089,69453588510942875629080341505186367249387714894836062963905717919305010230993968437248880693848681426,538121829633591382390139162992711937408229787815694000222939763628254037574422805300962790861783466478862943905754069,171958756209760191904382753602607567762319145000313483633627916806583116825337071503960875991335312060618316923148713434873441238,2562385144524194585234504974375826983453769418069925426841567828411381610465947575118952292765675229284648501722619161559,312791155337426096830383908004861692316133962166738943706246072804123731746331491103063182780232285156606184700095448,38182514119592420478717357085868078890338731910604549013607143922439522520044232960648407154186356206838009146329,312791155337426096830383908004861692316133057099195196435996474700084276973405588966418055076315479591042781410339802,312791155337426096830383908004861692316133057099195196435996474700084276973405588966255795799486266227651203400051675,38182514079275647887544752353113757047086777831097905542909358461567345982525080935376770248194609847946216319964,38182514079275647887520292503831009231096810245846780037104640965540601307894656888860964764573321062220365409245,4660951425692828111254149389300075789063238996677052380660406475308340166770410105249729151803494334944357342,41979636580850028591405075826180380643212674758319303362676205388196329222297877240638003193743983596275940259152781484600287,38182514128555774015639977927969677622349807817271452542771872805910633845785599298034091056503125700047584472032,312791155337426096830383908004861692316133057099195188208071732879685460275611086849561105159251082649859205940489185,341189497622158576710943570598282265288986379695390474827238819617881918442224161255633332855339613965452437321213760690504969186,2582562669242246015755757492965881993591845243489979437977184977692851798853759278246625596127711632832037882896836570083,2562385144524194585234504974375826983453769418069925426841567828411381610465947564226593481306182108774401546255335533540,38182514079275646585740223145124718300309211071692266971704845351584998678129240419175578394502561343770502212581,20991059103942202042241064750086774648453218349604559620316629263677489059820661540740141928071993663055640716124738054892518,5215247115260539538800385899242212436022229784981742006087512805898064898584055959269678063232277043608375012990562446311,5366550819054694338975537413226763913033735983780329321292434252570368470186605248017508845651035119669072464473340619752,661253098997324129927643381903680143884794683843569955996630354291520542949624639112084156699732524297737149138185193,651402597448225510124573621878644240433524749025953594329643280940459112506750336459230590136011295387535492140608490,646477346673676200223038741866126288707889781617145413496149744264928397285313185132803806854150680932434663641820139,636626845124577580419968981841090385256619846799529051829162670913866966842438882479950240290429452022233006644243436,641552095899126890321503861853608336982254814208337232662656207589397682063876033806377023572290066477333835143031789,46276480200464180960730147523537259374030252536796099986644653851102920626643872332389662121155168703222787252031336726244334,2582562669242246015755757392833337064559664326940768960231415911940025911597097325935321786499731280627381008941998779375,79967838809709166571133396226566492215301632639472623285567151957562764570791180524684334172678271006025260837872,20991059103942202042241064750086774648453218349604559620316629263677489059820661540740141928071993663055640716124738054892529,2562385144524194585234504974375826983453762003756607022245382360104956243931944065088513143077281514283087864251954605042,2562385144524194585234504974375826983453769418069925426841567828411381610465947558782740792506244660296170421861084146675,41979636580850028683145020465783241104661510443541179087573045232862060896232861336117111553280552938579921060723696030821364,2562385147830997679821593719972202121651243676359649837298900643639115130109042153768733938801963485067402287349435050997,312791155337426096830383908004861692316133057099195196435996474691104810913644521436974615464106636718276731866295286,2955837852688968134829719559098959938721162051115218938758774334750983380720069408474544506662075523169537522828195213376848050367479,312791155741088583962596881492423964745269863714427982101469747593764709131659094011526479635160995323298820351175672,80118145535006691897718322984761009785053676322602755757218849806639383267601011692585128591048817119463246769145,312791155337426106947586782864724294202364647635973874529608867816818429769225421983865471401914540120852369206520826,171958756179494519130038802432710857920128764598469627043101842757013266423140094909154510310962539188664268235491873896039295995,655096535529137492550724781888032704227750974582586706359288421541916562217525424610425790769569881849386430957202428,2562385144524194585234504974375826983453762003756606981800521626979733282428024440880740720208559417233279660864470887421,104211139471800262686424104271131509707053510712259843835067365452875311431486004106484511024761295095748105769738464224436584204164908821502,312791155337426105307115319665237607344256657177861206123289460855929286637487079732872706883835031832418600647502847]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3011295620173774964528146699988412014360539391013866434274775436967760884376924506968595103798524922075341136414036756808779457560255625052176974812974614377719549110104458629808186432832337923049231277093373609141067703499018275780166376784523386924296804019823899946240913669386366008701722986880892800614106351215080777124843452979625983823147252307915266242226481718068686263266825945277364019375119673854098142071184124994481813523179800224545867371695369778436144615512730636616500246791809880123391966247898127854609865602347119684344801431527292044455872126908816547355054388937804646639698718983583193576266116759493939959655961336929272382069447686032337732339089153960878600124769907341863802687880066484020931551628378192546201499464603243023734817074938353614799785930854974855816697220176729021929518285610122301194006710109283329030474489080666551998692068907659787713324033487694413844314886405511830724810961494718933264326648975046607071741225399870126837651518948185556250394911994507369116752645692293515076245790005826783717071072705932769881920492817442260151633084291960122776427874150293996396370569243788821628263552079432314669918588890417769399028110863732664932947269706197926115929027879097104152978687648947392185477675919999839761574772529597998388269452743183064771686723504067565674145022367576216684561096532591011502989368316655169972674300998451467607956031954169374617400198236808763065282955955498100484191286947390202109614486496095309031939362122136032560886904324977551818051591120280573494483012639920100066785750680013230549208264105970401592726150149486017437084860503982485704863819947011574988355385653209907317476698386124451802915829207548600808535473119512570765250396193254229489136635599785607852267462768586763650936861457958290173846213534874464351804817677209937519164202117457131251058173276838432909387158231875802312869327229343828692674088829833687518231845329284615585514402265207129695766979028611762765161555298038407516097599359871656988260921581711722048997751612924859810667304394524353974354935911815526670067002423144043685484360104842605167987503273448062189475500740198711948741319154061065373693339751690563461904602128888177166683373717632820206450971676533643380731753774425391826056206694569048293479238644237204451459546973229486312672841339623939684387606470990856521536820347122247888651972052536085293972776389639381027280782127154072836297777573732585487317934624419304939801757710336199641977373923265056430138615103579519435418399643703524411492026002543168696254508714680005043932708032374997522404933393785938224831775604017969903915144413153138446341132413413322880826448940316360848773487516408555532516072095675740403570366491412434375407057764865159220159702859663754596706186747617982663438193066495457881050624323763811586795183534850731563017310339589366328189854709443281913814475293795101748402940263703681414454079991222114887359669733472068694999733414783320251711182592556385353737968433308716121068530366086058939315631072708877906864134056073336)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951425692827952360867083145107214393214242148327651740185732669002904782371919945018803010551147674053632,6752628889271852174219410141926954440425594312271838125311261858796295893848149338083830525985047855774149633,3061200655156321280779615250733410241172121037647129050701887508505154321542021425037600820812222215001026426725419846955769444543490,25077355767040583932146608134008096695682015540405281001232067232646489087555166703414598854001391761876346795644707402993873430171986947,568963797081644037153426157610486720506984160418497027800315641194946643650142353858419893175428101286916,4660951425692827952360867083145107214393214242148327651740185732669002904781966162808176502798914148240567301,38182514079275646585740223145124718300309321553556999964141366309097135222940855279525478757713908766686111181830,655096535529137492550724781888032704227750974582586706359288421541916562217525424610425790769569881849386430957202439,312791155337426096830383908004861692316133057099195188208071487668424472105135150826473606574071597116853045155703816,646477346673676200223038741866126288707889781617145415144466786508446648858196350744322647681790916376693701775305737,1419778842146036702626886012984261816070148858827762815129437134172087717214807081216954616323382038915972412245158209749379436358666,171958756179494519130038802432710857920128764598469627043101788837119932121848529299734188065986904036488174335745033585935100939,11539956782058857273043172307179662115485244125926713234362126395240205334021107230405674877742604742475751322128701215412682724502252556,171958756179494519130038802432710857920128764598469629757310339432282534299979659519632176480985826631737800982134889167106190349,360820050377071305521206000866572258144673101942775749360201945160032150966805347714177796223397891011906435892113673506036755470,312791155337426096830383908004861692316133057099195191499482802736467977474758576746963639923740108522906981322828815,2562385144524194585234504974375826983453762003756606981800521626979733275485267155567148715065332233899000632663047515152,171958756179494519130038802432710857920128764598469627043101883208452200858463978340318509145858313883227021697159177793045638161,43962784309696056024887602489153649975572365179128458573077143650269323290479758727959048814822830494736466523910281281776658,5215247115260539538800385899242212436022229784981962983290369302599076906083418989660778431430021056702406543057560382484,3712296990905268523727214193662334431041268210249107994890508821501857094952516555370552441495804537260559691759636032533,2562385144524194585234504974375826983453762003756606981800521626979733275119668706112671755472602597082937093811788164118,568963797081644037153426157610486720506984160418497027800315641194946643650122546817791327091029715299351,312791155337426096830383908004861692316133962166738943706246072804123731746331487114730158318167370269760922788670488,41979636580850028591405075826180380645699290940368236573453116628930433422800157994624741780946303480741737744215448362265625,312791155337426096830383908004861692316133962166765920110770987330160043598239026569023079366399399676366414894181402,373681555305881471593365322530114930944713467979085016604394033187652997716788027919874665742288944956968445437554853670528592923,44045416305794837099756591902657746355550915764498993725433790045397113398693804525265895876608261049469709082902475915242524,45616907007968860239389743523652194642714598502569473381458753033798838305679393168365076501328389904215682722324808770628637,312791155337426100931779406453185946761374069051594820705798949756975192039595957186585560215348741350784154118237214,30506001937269170763403694930832417,312791155502564727900530665678915766079237962637016475731223748055501304761497265546144793355810714445585354730875939,249804955202312116807617151696780820800056598549422809095627129081943176890523914896324393111480554999674558362385386785751542822,99757478178645828038646971660450570450421823384796,7358112523893965311071368833660846126122579671636962393552202481337400531838645189900849028211806221814050179,7358112523893231053284666858286705392796062715648422789234661079567979443464291960421286815207348350845300151,271476600953441425685451465689044594169577741561971707802335670953521434227378974375235161613120982204102627613023912074286312924,5492981878554923642330932917457581427199197719852132937200,19263450046887023723007250109980250105509411010027908727682386079960797840219151307940526882508085188438354197144228636183127653326368255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 403217211352627376030327981727389517970634382868240853628709448306095655185570840456393466761429256997861310627484561876076283119646959716926708920021771273933884118778657631962142175601815909833065307291927140357638610385471992573420382248447562811970535769633073151400038910900216135641270330846037557994095627097405354949219911990659644079838990211954912919466740816194793847565738479334044702292903887189190808368892988704369994162719947690173211615932736910354374584618942392913908585913050542636416902735390825544320163367819291447595548318203894720272823703917537852241542685842962908094483308220031680503339253371572905243131021674234053353969004844440522417255502334769936284674100154944442843861330934371168299131566035007521278562480075208567870987203014207929833898104065140561372523091634965271071704173236830807106542926298009898194888574862310663973247220231753679294145112718487780958229718818385862165381987956131776243952843983737456449939446306841618162856068461789228667544548172282541252999568148160878124090068153918007213444376910561691761776170094345025300841495585215764003821923179783249518354983121497234047738448640654422244624374309928112630770535549955506236572690663275608737226628034145280135750433282357243244434526484093622851020786962521598102846523686389832336463586109129839904057901763228209462448896154510345484546019069960714312989095028993403465452369087861664930663534583116237195835703863791789082409993316448367863656597408494728685598709289029254675885778956061055484230381799521141693153965002509014663967333635813113881872203118063346742300441787033086703418216325464446216185872128817853297890351450840302137041580896171592354586583895409238890169929393294254259236636397620048228979244076246804306552388674248835012775637351832337850081479574130175694233257785776523962441921423582596873879270688822403120397740607066368669523428940126313833317800368592534305742615447894900623248617269128485560889399834608553936389022260664235426786859402197233338528716794426501203728816192802169158434771548430162414478546343222430394638921544932409784638787123179644034751058543081327929967375202419565949797592508913327412226021418315477103755178761907821263682716974375317968444359370756825372222374289924957247172227759648778911022692123484661200616287635991593307931490984234173896283149689088788930838837654933842408968683307420449370425387923264792180980878235113944547211519801472237379396585991955988871941841370403291947199128481788384202697435706949913657685238637873142813879470358452473796957472343675637468041256300602206157255982053734132475050664377424605446840000305376516090218788870425151166780372491572338155819054493490909827686461926275498168959867955435430897190481055214445030826478856687511124969168336754797551052786143682563323263332567601866867831901590361773835635214773688930583437386950545479792742045993848092358614174359959547872290423586174166290)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [315254232085235109345185228617350715888626375824709069595424935248593788060859399129652197558681030998742133687561917,109644420801002249915669364605645915758548490247313146918684025293505840497223834176355871735012241086,330047522103732358644608706,780531672905006594092909205876064321274901642964857034898089168177030033394169534940098910102138451108671094195102928073810486654397433017118488,611519768203051492358478682068256518177038026060583924185554037504842881195480689490797458972140133003202,611519768203051492357810822936690474294458608459954159090660930281034485842197048563954982114458228338635,611519768203051492357810822936690474294458608459954159090660930281034485842276282773016841953053889376205,55317535860915013011205407882665610775966468606130897922672462783781455575092515070638530450388270486152915562448,5009569941119397825395186261497368365420204920503944471285660849226760827929162076937291964136250952944562132,538121378364803700182867543310614449098250457049848254277375807492449718172280409230336025756403406132139196118314969,101606149483936315501319680604632408979298173968336712748519869734241798776069204465519662276960644678823842069893983217267437546827438731263]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 41215199483061750896755523974768071589764632485223911383519809550320162879552193371240789772633527592854145571709756122554171209896396311404025521790732245625169476260757677563161744795531692429816652394600869538318483258380694720807096173312267403204816034914263793395868543217237117940010589433090035031307809279923662100113531262945928184727247156799695196077085571181373797932447433505647570815833872937879240989863207163897267893120734432920439644934501260047270460557133819873480302454953831025935952501557130015695081896107453295528591714438997571009396895810989793272273900157307046604568344618403585360574531249646095207632591175986386469909358075610648827139198227489558595209391394540022978956765149477948036963515092377573511138221868293086506699408735566548387181312356779952715739583758006647792176522963859703740712257701168325915323066718780753409724383475161966956618719215465981090696325324559010431889182337811918098679718119028567852229949536731408797811936480003266058921374902523413436218337563857324221213064494438453916735633879991862203991013540510124111974341070657946054176370703613127389232728811547203558636410958301655047577212900480517785064106108110199954443742950351207165691222233474282433756981766190377744365335516901083738614376744209275386202923579815812673019316495058696704021091523669843490902464794816463110928266675856877626706267449136968695647238379459648776269693732910285716011093605335365538144045239728568485529944361045480411638419724573908132351269659690606378038166346165693399830065438831686320098846278617297830221095419786861725565280870367462099962725192908558678615574306467255920598896903939003738971508958550922166859284853570258675481100640914213971300772190107527613705744091951103032778772162737454852880372941344263921107637366230522260036989396821527187378200283547094989891428378432726816174048632320204694653803753498970022878980547034157908931668076675148359140285067388278813291028513579436534268825065896441159528415384841331926039849866657480890137308542843033977590507014728152114343994819457305345718979263578687091869247295472456894067827768887592051696357286383547580667947480445523674143383334895025729779596646179677895164051331159380854431278337591166047071457218013770318597858208614296462882564676154986464920481033973613128529814801845333611123459356870025295069946093034726146840266332290325846576426816369728532852825034172117807646679202619055559111422305296987523083872036847871401748283463839445555794413549253490256926267755420814890674972964807542854065461878222794119298358324209904474657527635640449423857126844721911855472938639817364805757982912180137097346873708215674833936843591448784569168597991864140270440614061221020275072196917453362147143571974845749409081606692665527555483982041010384066648366184369314362527097443327532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36601582959330547511319,453161253772615786587794701374796683476717310821451292186053466882020658895534124491696116449480178918881558943346719,2562385144524194585234504974375826984243000887617761426612120553736603679082631095854893472622961009547172138990432268321,312791155337426096830383908004861692412475694289277517896987372282300253794266489198976579753640763710123745548021796,2562385144524194585235325326953851345362725684192233256246164757581490463906543397959172681302223958992625483835752165414,2562385144524194643470329161761041151311968047392569168171375121853092746721104056565519521759938502423465118219469172775,2562385144524194585234504974375826984060875678971599326213420999971898781584905454693755392505603596134149873247560249389,568963797081644037153426157610486720682230396576919734610760082935145350716963592965596256287185598263346,4660951425692827952360867083145107214393214242148327774345822254868615593257253461462114245534114516142502042,4660951425692827952360867083145107214393214242148327651740185732669002904782534169318327702090900526491349151,312791155337426103939249161179961390997039551446140724081209088302026020339519945800253753974846752407217108045377698,20991059103942202042241064750086774654918663271364701606806491576210257339044913937243287327727296590210434252681614125543587,186104251986525289781412555755427704999,568963797081644050581699945956104481083712152994035755437318033191334526625097928088550499723315463172264,4660951425692827952361861972555295267506479124606858288160264394700775782522921676180753627997490744647594153,28559851261624356414425208422183084,1916619174420065304151186032459043423760558,15745153735370926483165619799890099252045656241,38182514079275646585748373279172941775229870960506408680509545487460678112233214615368373637881486811995626909874,38182514079275647820750327271539224293580114631246791170700677680914314504996400034468889994016063069032919707829,4660951425692827952361861972555290744046615127230550720868766162179135558295884390775197393407235991403606200,4660951425692827952360867083145107214393214245441345782222915961710977014589109613775909242004067352121028795,5124464892984450321182428104989319159338816837339409579411482744373610020701384016684264857117468709822453504168570237127,34401264537855543892709534736855262,312791155337426096830383908004861692412475694289277517896987372282300253794266491193224300853668267651894897899843809,5124467356060794505784291662981946362273961184366592507441193055842531210240332851140471617903759427230505571893899276515,38182514099434170886295241803852687378604208168795888433485857714667869622859525650479930472155217935534762602724,38182514079275646952899663581748082048265191043715333578023593890726154544704642677021714704040202666902284251418,568963797081644037153426157610486720682230396576919734610760082935145350716963592965596256287187477311774,568963797081644037153851146086101034821435948793326974127967209435055725561874830280648335398177796632990,38182514079275646585740223145124718312069786900546572008909591342323390161499006501050179516823590190580559360421,4660951425692827952361861972555290744046493787723690288003436875319381885401103346776661957457965443916607910,312791155337426096830383908004861692412475694289277517896987372282300253794266491193224300857295045110738786229268904,1802583365057166528735990624685,3107082175728649323026608371364013827363050139546437275841491389132890414801849072174199574288270176016638790654742344110,34401264526974030852446775298765231,312791155337426096830383908004861692412475694289277517896987372282300253794266490528610302964837108658835255015354801,2582562669242246015755757392833338059449052288339508789751401482669679134536045109255576114173878648688155849091480400306,36030112684215628106932716887841366248104068564668153775556882819122582565270745027671104299722053457962850478744722181566899,36030112684215628106932716887841366250590927617390225721021084862409837819757525383551313522166818116788952363514167549866420,36030112684213072837534054981363750370725787466368101512230974769882180172594466314735238091473712448199074808096264649028021,4398207114772507318418181807386756663439583951434716362468862006211953129298357234937167155070108898488937856622194176438,30493768945594740821242328087985940039069409002615089000931046030510641710269032580117723768491278686483710737595872409924025,904031575804392245143645056591249485087679647024525754,8495681111628227519774159620090196580951210388466129407265994708414604298161845394322879827808724316506403261,11539956782058857273043172307179662115485277517025908896982925881560496243896668124466595006877310967583786738094672772672666433354838462,4660951425692828062365285957272407909037769977073999163528762613195274526669551903750039697106505858935796159,4660951426786553610276593247469707073273831639091247712595409304497178978642635804848097190591457003627983296,36672854840491326939714692990677441,13787312315978377756131727500785522996222198788167175906161778288876992066587406079437280655290439467824410023661724041808264653727688995979418251714,38182514097194426144117443561174082015475469755261220698101289385241690090068343064867492244688304592663661883843,568904646974549207287649300445186943693542395172163446872746841709068647199093828405830044644047135851599387768762820,38182514079275647453521625125711345553414645245743419443254811206335946881939725290031790662287284475944300032453,38182514079275647620452653790521876402976387048729322018708492955197672569995058614444146607238122626190848143814,312791155337426103939616312470263966129901893607161917686087643436611286478102455704194271241933612717783996063396295,38182514103913660370659004337541022738856028321876868327672656254915751834674532615405371382074676428819520401864,38182514103913660370659004336751746801525876372378149197892122657474166168779705889700409870164356839439868211657,4660951425692828107187040508346120199460263001815658154652132516608095994881378822904141618142625029618250186,38182514079275647453521625125711382609598403413724137104457146420733139957532704173535890722607545337982218252747,4660951425692827952361861972555290744046615107483692465882512876887273473739134713926564275513890138939830732,205443057468153533183767937111758774048339088557563666719677070182508466677024479080359239631007783737104485933225116675159257554895308435917,312775163651655121966632982683648326016922944668785083897140155773256795469929226883098387703938684079881028906451432006800749007,312791155337426103939249153029827646337830121869628879571849067312032878960106768527071377626731760161420755421213136,38182514097194426144088925057505399210267711515623489403846568827730366982559437098576530906491617878777094320593,15991860620634717729463185129722972640995274978540229792971892118506311756051538469985392280144831033718060308036165600855752320321958355,114581258940953230783662795871931788371922843662769579068487051219523921269679788469779021732003831224813516254393543948845901788944220609656636072636884,1952131423417323941584861502726614164556359193430057574991014919696126690106695587029143416906229589461629253908953630743363674288597,4660466868015507106100422969163327811189716748673786113084011274065401138341038440881949853197357630067491176175756227030,12721086361303743003713879915909608118536805506867656718110815575957147357767949133322043015127072959185252088485160116536405589835755995,2562385144524194665870237440857324824982206868398472708724114174927650204850857622020343807917516185095658180986936603107,4660466868015507106100423069332539884694099652704755948749254433818708933031295603140694714389472596224780491371894125028,38182514079275646952899663581748044992080991096561971830918715220177394347362521008708563194748960072982620910054,102680481453307633875054341325883136489733688472043,38182514079275647587061560066446980476864025135596585710730246473125232089980712849233291271480352703217632653804,1101591521132577415210826657111652537768776773377929710,2417957532231781228662201654803743699453732154899335854323199116366104169351049933334422680938953518754769104991269806033308370448884,14117814977516850173383654939341301,851498925945255258636606730394788912770265254566109777393832070677978236636384264467425278480564428123227837189912751822811942776154184828639128105185817087]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26283049609347884094502211017306160838038578417598563048367371385293327199851631236464721735955093238955033894281297178219230137116247488854458606154766739365763969922311380485759244357045499730289758615117940003930919309711889757239858963541044500908010074480153088138683587061314498179884554632157518268569763794566328516277236980753468466804743203739827351978258927755940696896478323429611941079698434968935714057083955834133464519702573017097439941732011438326293311663112237651174405283608757811718985898369747657150003386592917410852327128534770065727032325750297271880513793475334101448806578791217974351137078956107086941797912258224464680271041602861327874878679926084099763669369667418238281292155051253488743177660140227224908124074183213505757855478310692433079021064350094344891378986207775491844048839381616528506044883348750773592421174279090850379524226195008772319010919786788927221729928153852083437667904005656024268768702426575885483081218395267726302882224112540546172587048762601543100122910340654055748328394146997487149043701031080492620607898567796016470832165639356632337684494178759874498483717663498332386698768494616162301773268981919419285395924784056952289573626711788018607190277737039013993892445053697502605050649738637461240383935674380283041182122271099392325953013873870253067225705264361681660791636171895752657776300927379726139616310761622354904563557214132363995965363802360979053990936923256243060036857691058424658834358010436924888222995005272084830064886863557458187026219945068496389482067941577925286064442374311980381202747954221418770073434130229758402399109521842192727150908103504651497720898648422711295695027613196721044087901533362118671336546223532268375465950850528326404727181745764008919200247660648349131933089126287584625217505691316405867163175590346223101528214062277117864203771219266424793588685677417757560115804847423893114195968275088386898357504636027551768681373418627273585350728469630796000597510029595694633672966070743011026935008326987930522194790568481635092537480006523821723209077019315511497844563110612880934077560897058275388500407120991698376410997437014575071864664832403745418975655262333840261217047756596249142392828879792242967533450352109937719391198651611045398850855448317056119612600805970048303193712894226918018424922271838227467761192028489153421090610154137589079030914536197787416382416644667660929776679057295460217931954738397543321580031185188413054569121559220786552053896533008866527200909813623399900408683345367195274403524661600245098780006707438044470051771510967776693465690207777445939032880647984599233058692963700488645638006849954206714074465305611246576187789587947503850683895909839821000953719066513724765790297006532090915355417525377218081194539487207355604546010464770786455988657984519574998842734296229151331288868345063627785857274908174193514121166153138560961370828118455233475952649376457735598876265537853203967978770920066522609625446049066091142516152762683305673495140637661160824835799697747595446163030349744707930349516265028887141398756620215561741971829632510675774102434094085355806946542245297953853324526468743700692740386942275658009039935080385717823459154503245053317590946043485488947445646148234563637915801636207808402748940002169764616)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [115375382276980784525261717960291259354725442012417051728153605174657892262041823620170532225715065624985117645213220852626061783685933412880,454392566466253114063178421377926474972391541658764603058763956235040757156242574376517244627483030857686065910755858,4660951425692827952360867083145107215939259350306775486530302693201143120313394843046355571028178162229031578,938649673244288866579674741213599810629056157563604285006352687422821450676323414036676037783192206006774255253772805609677012463603185906444842982814364315,11403541431076853574919269791796684128161962136507204874202600990789206445378568671956856841386012485632638958716399920625220397599666847,1408686131531401370263126998331309259538517234400539645226947188650008577167367585130412498248017265772800609627697863793695539704487,94535325958626158780769667540415792050055119879591632826480169572393128919885921468436062746599612771042269012901325885116347666568212230829,853697654553109754812817028645696171924610558721109319707721908633680981369151402099250231839030853553015472168854182890713282071164313422377825,312791155337426096830383908004861692419886388000465754405301167946791471317288429900663514094616598935803181641347985,20122051956273055667550300398203795,23139521292803225157902272473505643232235181003105539187130000584020095690498782825013935270302579271453554876706538532221948,20991059103942202042241064750086774655415986507774488248961873825964016223404360675836589383622603364076156313516409903756287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1079629487524370107505506160822661809527856741793860956990482723996831438666933750075908031669780146897849845572557532872240344982287285694767710517702591505982139745364523144350060032169805635937794234938965151833581307985350706052384822819754140100284759594322264506355855840720914235917607678301034796574443565695266712049320126164907555207253622973070302161938692276189912383725997629957807514949711834317684417103144875864089251985747472128119499847064301236925146455730581540659346866794057692238383275367581051550159327688771400453986112754264710918024865843707326330628348131721142630896447494507556296478915521397026854047371690453244403056508480278499746908940613154417744495097976608062767974500414707941272535034088700573692185348162294250464837834581874655457505472128776101689575605339260175785415337714643248118281844579636433456557611144806709062673701436001169432264856094508343499394140709756716135679415424044591036667253962140878183318640680213397289171231630987204650797159551596340707608101388957820770694971137226659385709577518202187203692284242885104594675352315230419477727214751018492200712757022126247466733707657063826592990380876293091228776295781876065145954191797828797942814082972050490135833200776863140642341777886276008945870593278596528451222567821823203312544791988702355991120084001444980978616040205822299181496085787543127503794831766762181163614159732957587454632034376592056347833473964784930235964362684842967023648789951558781260648089402371000944941008092409552677858408027326306799885754518404377010530137081833729637990644465729935273365774791157293925129601996789337638856096120203124725182929188402612556115158242633063973875460885905724271852866888339475248808345924780651568081693843213872857359055946883338766801553858519007416926811687953061088221043476146798326500697325307715835299618393773187675591294430942746156284126884223255347763617934183843538715449173834814641388352157900284461024291525004665700070079354902036787184992787234086220264839390406859554565712681816164000061442700385590105023208245867649856627771603791966659709696260464535575189247375798472595004117927042853531826636767591315901619750082634878263804810283116149030730664260411885165033800553230241195046366606631352813349373444723401533833216812233778129565269080828254720983561477972124074558745776467763555006100370024663133029757001457709254174035435683040128256750702019583617727609554924924643303626189373940689736198254851991489433412239814306149924793511296533703904227823443684891666238535751001717889011139490225535791716808001294629623373726232860416505908698265170751712162033342712195261183457694594542206323719221267822336380611341691360370167581296793900359105951740994919040729647552427315141713980758212224822647722207258387394850720158058002459372493035264649755418353337553048819828094970693009378938772)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588510942875629080341505186367272425582264464728333507518368976460699924580710066716617155392989,774433390253065492732065116491086168712584358189509959720547942958955045950743586490800573161126968815608779075255674187345057504938018765649377,312791155722740595034676309403516226411495417694199893155564779095287925647941926491007189490503198456197828487263733,22757054090728302035776125115357148188723560956130856669856031091872183556663663182106482184004501730230454692952116421745157018225773658185577225626333290904342908457917199871]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 603495315034548412595255218525577079828121205019728108747117388798306977800150647954167956493579957928229502795585029287557156027693015386723996956959104668570514282678999296170181069668352949301042282994546292067123408792249994584990019659248239930151269219830417957295194586689419328535484511357407306538997081719290493171008778706704779056156157442167726011611989441869530888729398293612189090713186401966212646026989955714401045410598842425824496260734356135385526289263464340222137730193643164612337082225684891465970542217777913298873198562178521932849446189164796062562709381666820317166155058011138348489907410003734843008453858006643396886607735678313713044326016095534337317573233690613586870004560207307970350242122878848912849017671601325829813358412723468224587969270778184582618186482857781373427481276863485367507296274871110440542093571714119903598853705365146079494851363181986469327321732684891326093071134429246229123452729621498763467978279837089463496055348529536854236606259242066273756215166082172548351151681974155849611846459851194454291941187956528595622318808356125935834787967355362871001877964860647780030484190654121724717508372885947836123124509359109876526619717835647347873754064069694884519667383323825631279976403195132259466375104158862468716944958592794018425292945464626373144743575794290824378229102508815297996299638239683550561734362154495518336764780403851388592074864379124629527472482929676641118715122525042879851810707264230999492323802292586007315921702492692196047849538666274847674843372922689115399792198575642004615425390538219545235014694514801143766870139240486799238320573776574047487291248451999056018131579087536722331751078489893377723876431125339750597810077945681363753677197997656319052822231015809577032193080601610618623819238969711729361805081159844570490277626818284908790588970299199473063351137558325883148956508191894415522250500879706004752586802473555280673683449295729935816496808378238657097007504259729130554879435862526418402968295102233739914799322235446017448883679294838787499633299582817451941425477512481752382708464704254775598447748727919940979142234201429339176891915877369856446039606497279654374571269072788851471535159296718565534905771994011911500684272739815725368909664314483162945320698270580424919535017966949770270115821743324992197610975764381625837366364828911140706383787814408163559285046415693293212587361367825998216229971294368483872569614935689140371605869616489512374672177272011827635581833148785706795538196491352117173849084486019334920571348323185302307295457425741556472867491287244418105731149101363026316970265780815690771802303587664622657790125000354527287158561641469111316910323150903850306874181390144510228457636027241241821764181574675901775593708663082805117372025)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221253777206497690471375144820220872523790873542842273647206946412355116024777273736731670290]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 275 s19 13824 (Replay.Compact.unpack 275 13824 242038048170351893503677903267577850545428117014496785376767889032096656347251005999784394737318315341066787598449434826363088219271058324167657727859845787673973013975422624055973488159755513808067941315328088321592841094199997736014504798719319679524826090201051849317798281839997437750997680197703498243312531383880144527779208643312467140614369758678634406005195930390034228516374799206969560788333398507885199664684090672598675253041522912890288587370178040947057697412794130606503324841239326414316295364828348573564760755559249626571658410355600354108026505944185855507187700479201765764666807983072902140273365811682782774692070209337794653380592226231443887393022112062270736058243776356588489222948170099630363926969771467323952713356860674150622771592979750695575659387196085175128258055240611912638671031968450086403384625583148573113908545549874429172504781323092030234106400415871533972066157684556153824579543701543678295778944520491468740027459070723219599196294828516137063089494149692385027296207888433847325075120116614009556589536977523289428511557299208207248350982674024657667622075153318975099549562818883058086800242405453228791358212986974036519893401601761161091473207863474757728937488051872069852024911127299480922022689090510177445755678905688362845852666259234681414767678890088455862319189112868318539010611261978026108354913784475870763577664099766759371030293546051285963561421419763888777114777255990705088050949009288132071066584012464271926266586153555241518713)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967241240388821705670361751566825447281578524386968757075976 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14098
  rw [show get s20 14098 = 32566525340634699967241240388821705670361751566825447281578524386968757075976 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967241240388821705670361751566825447281578524386968757075976)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967241240388821705670361751566825447281578524386968757075976 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967241240388821705670361751566825447281578524386968757075976 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b36,b38,b39,b48,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b36 b38 b39 b48 b49 b56 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
