import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4309253)))) (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4342023) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108))) (.fork (leaf 4309261) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260111) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 64327134912533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4325655))) (.fork (leaf 4342039) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110829595))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 15944730714125) (.fork (leaf 18144022454295) (leaf 17044242358287))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 2, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241161)))) (.fork (.fork (leaf 92915779313703) (.fork (leaf 57727112224777) (leaf 92915779313701))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 732891937394506634678946267144) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58827831894059) (leaf 737863646672391243276268879882)) (.fork (leaf 737863646672391242176757252106) (.fork (leaf 4309291) (leaf 4358443)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [23, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742816009595297080363077369868) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451))) (.fork (leaf 64324987297813) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 35737953542185) (leaf 35737953542169))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026805))) (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 35738221977645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672697))) (.fork (leaf 106107234672673) (.fork (leaf 106111529656383) (leaf 106107234656313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325697) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042021381))) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 4342085))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 57729259970569) (leaf 110507965620293))) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 831958574674898568059919368208) (leaf 4309329))) (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 63227757764691))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4342099) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305946709) (leaf 68727329235029)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 52232641470487) (leaf 47834326425623))) (.fork (leaf 65426781003799) (.fork (leaf 52232641372183) (leaf 65426780905495))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4276567))) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 48934106603593))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 69825364451415)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124802288148579))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4309349))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))) (.fork (.fork (leaf 4391273) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 61030076801067) (.fork (leaf 67627146567723) (leaf 68726792429613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 67627683438643))) (.fork (leaf 63228563054643) (.fork (leaf 66528440393843) (leaf 68727597867123))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306159701) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4276597)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759))) (.fork (leaf 69826975162455) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 4596271)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456841) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 114912723607693) (leaf 130305886625933))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 86, 102, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1000319631452539333066965942292)))) (.fork (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782210711))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 135804115935383) (leaf 4407703)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 87421711769627))) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571549) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 4489631))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 1039938548413040041170150916132)))) (.fork (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [90, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617059377319) (leaf 100616656707719)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 92919941079177))) (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447402025))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919806631977) (leaf 128104447385641)) (.fork (leaf 128105521160329) (.fork (leaf 101716168089641) (leaf 128104447156265)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 116, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (leaf 130303739076749) (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748006745675908585750626348) (leaf 1059748007188411278803332268076)) (.fork (leaf 1059733499635840533035654152236) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4571565))) (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702859460773) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (leaf 103916399648923)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187765))) (.fork (leaf 106115557187757) (.fork (leaf 139101174472891) (leaf 106115557138605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1099366924185760434108920725564) (.fork (leaf 4489661) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 106115691421761) (.fork (leaf 106115691323457) (leaf 106115691192385)))) (.fork (.fork (leaf 141300197744705) (.fork (leaf 106115557171265) (leaf 106115557105729))) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (.fork (leaf 141300197630017) (leaf 141300197498945)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 1119166712108022117865006071876) (leaf 4587973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906121)) (.fork (leaf 128107668906057) (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 132507057660109)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4587981))) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 4587983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 4407767)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 136904298930377) (.fork (leaf 123709622394969) (leaf 1168690358493065901385463300184))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 139103053766861))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 123709890863197) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456927) (leaf 4522463)) (.fork (leaf 4587999) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 131407546245347) (leaf 138004616012003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728683) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873101) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 132507057627245) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 132507192107241)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 135805995344083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4407799) (leaf 136905775554777))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 94] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1482805) (.fork (leaf 1548349) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 25 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 94019585925161) (leaf 95119097569321)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 95119231787051))) (.fork (leaf 138000185909291) (.fork (leaf 138000320127021) (leaf 138002199175241))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 20 (by decide)),(uniqueC h sub rfl (by decide) 19 21 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 20 21 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 20 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 21 60 (by decide)),(uniqueC h sub rfl (by decide) 35 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 11274616843) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 13422362635))) (.fork (leaf 13825064971) (.fork (leaf 14362001419) (leaf 16643981323))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912449547) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) :=
  ⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 21 0 (by decide))⟩⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 117657408552976)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11275493416))))) :=
  ⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825630286))))) :=
  ⟨⟨⟨(jointC h 8 0 21 0 (by decide)),(jointC h 8 1 21 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362501206) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 21 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 117657945423896)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11274616867))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩,⟨(jointC h 16 0 21 0 (by decide)),⟨(jointC h 16 1 21 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14362632278) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 11274838056) (leaf 109962437656616)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) :=
  ⟨⟨⟨(jointC h 19 0 21 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩,⟨(jointC h 21 0 22 0 (by decide)),⟨(jointC h 21 0 25 0 (by decide)),(jointC h 21 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 117659287601196)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 13087653934) (leaf 109962840309806))))) :=
  ⟨⟨⟨(jointC h 21 0 32 0 (by decide)),(jointC h 21 0 32 1 (by decide))⟩,⟨(jointC h 21 0 35 0 (by decide)),⟨(jointC h 21 0 38 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 59 0 (by decide)),⟨(jointC h 21 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 117659824472116))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166))))) :=
  ⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 117659958689846) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))))) :=
  ⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646))))) :=
  ⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003))))) :=
  ⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940363) (leaf 4071435)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 22885302288) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 28790882320))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30669930512) (leaf 31609454608)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (.fork (leaf 2301971) (leaf 2302099))) (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465939))))) :=
  ⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482195) (leaf 2482323)) (.fork (leaf 2531347) (.fork (leaf 2531475) (leaf 2793619)))) (.fork (.fork (leaf 2810003) (.fork (leaf 3088403) (leaf 3088531))) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683))))) :=
  ⟨⟨⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩,⟨(endpointC h 8 0 61 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571))) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 22080061464) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (leaf 28522512408) (.fork (leaf 29462036504) (leaf 30133125144))))) :=
  ⟨⟨⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938431512) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))) (.fork (leaf 2465955) (.fork (leaf 2482211) (leaf 2531363))))) :=
  ⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩,⟨(endpointC h 16 1 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 18858967080) (leaf 22080192552))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072))) (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 22885531692))))) :=
  ⟨⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 62 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩⟩,⟨(endpointC h 21 0 11 0 (by decide)),⟨(endpointC h 21 0 19 0 (by decide)),(endpointC h 21 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28925329452)))) (.fork (.fork (leaf 29462200364) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 34159820844) (.fork (leaf 19932758062) (leaf 25301467182))))) :=
  ⟨⟨⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 26 1 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩,⟨(endpointC h 21 0 61 1 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 30938660916))))) :=
  ⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726))) (.fork (leaf 25569968182) (.fork (leaf 25704185910) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 62 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791193654) (leaf 30670241846)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2465987) (leaf 2482243))))) :=
  ⟨⟨⟨(endpointC h 26 0 21 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 1 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451))) (.fork (leaf 3088579) (.fork (leaf 3121219) (leaf 3121347))))) :=
  ⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 41 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3514563) (leaf 3580099)))) (.fork (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939))) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 21 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 30133518408) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 34160050248) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (leaf 20738326606) (.fork (leaf 25301729358) (leaf 25570164814))))) :=
  ⟨⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18859343958))) (.fork (leaf 19933085782) (.fork (leaf 25301794902) (leaf 25570230358))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912407638) (leaf 29462544470)) (.fork (leaf 30670504022) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 34160164950) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 20738670712))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 26 1 (by decide))⟩,⟨(endpointC h 42 0 35 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨(endpointC h 59 0 21 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543977080) (leaf 22886154360)) (.fork (leaf 23020372088) (.fork (leaf 25570508920) (leaf 25704726648)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28791734392) (leaf 30133911672))) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320))))) :=
  ⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25570541692))))) :=
  ⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704759420) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4309253)))) (.fork (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4342023) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108))) (.fork (leaf 4309261) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 64327134912533)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4325655))) (.fork (leaf 4342039) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110829595)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 15944730714125) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4309285) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241161)))) (.fork (.fork (leaf 92915779313703) (.fork (leaf 57727112224777) (leaf 92915779313701))) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 732891937394506634678946267144) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 737863646672391243276268879882)) (.fork (leaf 737863646672391242176757252106) (.fork (leaf 4309291) (leaf 4358443)))) (.fork (.fork (leaf 95110776053797) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388)))))) (.fork (.fork (.fork (.fork (leaf 742816009595297080363077369868) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451))) (.fork (leaf 64324987297813) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026805))) (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672697))) (.fork (leaf 106107234672673) (.fork (leaf 106111529656383) (leaf 106107234656313))))) (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985)))) (.fork (.fork (leaf 106111529656369) (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042021381))) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 48933972287557) (leaf 4342085))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 57729259970569) (leaf 110507965620293))) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 831958574674898568059919368208) (leaf 4309329))) (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4342099) (.fork (leaf 46734814781461) (leaf 64327135158293)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305946709) (leaf 68727329235029)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 52232641470487) (leaf 47834326425623))) (.fork (leaf 65426781003799) (.fork (leaf 52232641372183) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 4276567))) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 69825364451415)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124802288148579))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328209031205) (.fork (leaf 881482221023039860632889884708) (leaf 4309349))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))) (.fork (.fork (leaf 4391273) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 61030076801067) (.fork (leaf 67627146567723) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 4334095) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 67627683438643))) (.fork (leaf 63228563054643) (.fork (leaf 66528440393843) (leaf 68727597867123)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 64329148440629)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4276597)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759))) (.fork (leaf 69826975162455) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 89619258433539) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 4596271)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 114912723607693) (leaf 130305886625933))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1000319631452539333066965942292)))) (.fork (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 135804115935383) (leaf 4407703)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 87421711769627))) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571549) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 4489631))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 1039938548413040041170150916132)))) (.fork (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 100616656707719)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 92919941079177))) (.fork (leaf 128104447402121) (.fork (leaf 92919940849705) (leaf 128104447402025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919806631977) (leaf 128104447385641)) (.fork (leaf 128105521160329) (.fork (leaf 101716168089641) (leaf 128104447156265)))) (.fork (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 102816082665643) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (leaf 130303739076749) (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468)))))) (.fork (.fork (.fork (.fork (leaf 1059748006745675908585750626348) (leaf 1059748007188411278803332268076)) (.fork (leaf 1059733499635840533035654152236) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4571565))) (.fork (leaf 131403384971407) (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702859460773) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 103916399648923)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187765))) (.fork (leaf 106115557187757) (.fork (leaf 139101174472891) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1099366924185760434108920725564) (.fork (leaf 4489661) (leaf 106115691405495))) (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 106115691421761) (.fork (leaf 106115691323457) (leaf 106115691192385)))) (.fork (.fork (leaf 141300197744705) (.fork (leaf 106115557171265) (leaf 106115557105729))) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273)))))) (.fork (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (.fork (leaf 141300197630017) (leaf 141300197498945)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 1119166712108022117865006071876) (leaf 4587973))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906121)) (.fork (leaf 128107668906057) (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 123709622460617)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 132507057660109)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4587981))) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 4587983))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 4407767)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 136904298930377) (.fork (leaf 123709622394969) (leaf 1168690358493065901385463300184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 139103053766861))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 123709890863197) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4522463)) (.fork (leaf 4587999) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 131407546245347) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728683) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873101) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 132507057627245) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 132507192107241)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 135805995344083))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4407799) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 4432411) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1482805) (.fork (leaf 1548349) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1761367) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1925227)))) (.fork (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 94019585925161) (leaf 95119097569321)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 95119231787051))) (.fork (leaf 138000185909291) (.fork (leaf 138000320127021) (leaf 138002199175241))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 11274616843) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 13422362635))) (.fork (leaf 13825064971) (.fork (leaf 14362001419) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 117657408552976)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 11275493416)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1204291)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 117657945423896)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11274616867))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14362632278) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 11274838056) (leaf 109962437656616)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 117659287601196)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 13087653934) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 117659824472116))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 117659958689846) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))) (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 4071435)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 22885302288) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 28790882320))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31609454608)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (.fork (leaf 2301971) (leaf 2302099))) (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482195) (leaf 2482323)) (.fork (leaf 2531347) (.fork (leaf 2531475) (leaf 2793619)))) (.fork (.fork (leaf 2810003) (.fork (leaf 3088403) (leaf 3088531))) (.fork (leaf 3121171) (.fork (leaf 3121299) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571))) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 19932577816)))))) (.fork (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 22080061464) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (.fork (leaf 25703940120) (leaf 26911899672))) (.fork (leaf 28522512408) (.fork (leaf 29462036504) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30938431512) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))) (.fork (leaf 2465955) (.fork (leaf 2482211) (leaf 2531363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695331) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 4169891) (.fork (leaf 18858967080) (leaf 22080192552)))))) (.fork (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 25704071208) (.fork (leaf 26912030760) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072))) (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 22885531692))))) (.fork (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28925329452)))) (.fork (.fork (leaf 29462200364) (.fork (leaf 32280772652) (leaf 33354514476))) (.fork (leaf 34159820844) (.fork (leaf 19932758062) (leaf 25301467182))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 19932807220) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 26912129076) (.fork (leaf 30670225460) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18859081782) (.fork (leaf 19932823606) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726))) (.fork (leaf 25569968182) (.fork (leaf 25704185910) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 28791193654) (leaf 30670241846)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2465987) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451))) (.fork (leaf 3088579) (.fork (leaf 3121219) (leaf 3121347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (.fork (leaf 3514563) (leaf 3580099)))) (.fork (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939))) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (.fork (leaf 19932971080) (leaf 20201406536))) (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656)))))) (.fork (.fork (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 30133518408) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 34160050248) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (leaf 20738326606) (.fork (leaf 25301729358) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18859343958))) (.fork (leaf 19933085782) (.fork (leaf 25301794902) (leaf 25570230358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 29462544470)) (.fork (leaf 30670504022) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 34160164950) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 20738670712))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22886154360)) (.fork (leaf 23020372088) (.fork (leaf 25570508920) (leaf 25704726648)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28791734392) (leaf 30133911672))) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320)))))) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25570541692))))) (.fork (.fork (.fork (leaf 25704759420) (leaf 26912718972)) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (.fork (leaf 30670815356) (leaf 30939250812))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169728,2795589178279578608743152335584827031729545696354209435652,285803329859308732636102202275495612423,20771574470293638699956496865169621,42512821916204311943080085215842528,128285431259268473839669231767760081135,32453915510862602248068972507795697,249914985269416724659593102111327424762,24016036961624486269438030772441339,14632392692463327547788655749310171495983551493400631133591594746070805667635188044032,20690524005632799895388787100553489,186104251976621770942652866670885540116,334986226591490000208748862462601466133,334985658515652789990457702792176603415,124842764731548910508548775724322555802199911387376537002796290793138579090418243643478299,1022711928680885734688292689140179148224388938006169309252357160305625461705451555813274522040,43242988661935772078342186262139322,128674818065444995950385098838413258022225484409066116337741050390018719171329189188100843560480437439182558494385795034177980678240613388880505681207711523170518404167153301426687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 443166881070749528348914145840833627890811586820520311466273228774498221034414474919491009773834510353835115922761801371551090716252214392362966755150644954587259299460060622618397022757762065175768707345148877720383158438423888544063042791278735562084816520193096920552990708113171505048211204879427283248008938705522824576502817185025763960612116349018376397122588163074881244513336555134694244207846500195353230003933124570610096164546449464121968847227349595170096832477779687062602388024490075175705825251812274486702510449249724486368535349910993529951042287956419695359533765610757348280641317170135793048395489881753137663033647664362825450513025836127389763279672880714374789033396316390705274340454062051897308517394092994516898558634980332225499585031755767151220528679740139485837404200323159675934936561434578127748813913078536783120534526881452319788991323408982629734352385850016324725243600429732548398938319537088071253680852332167993766396050847782786859051301912257260572007683365585630787932422733292374319938673742378900723578832104941620301358388673184042039970912472097544748616001190071734554573171993301085107079938787917403954627044554686783953272763585938010704346512639584460413421270213997068947100691782000530672205721543328043676844335610550275330412231753074852305925894530104646320803488087847486720445305705970202296167036612771578002036731970140274218770767533792037484031930626011510019218798344285151359961244624294205522822211062904598851256855831837706526882961639393137626054942732616936360940182475448340929861430661245066762421225512863269952852740138610553208893984092337743518029427073619579285164564958086600530838324218665123856285707518383108643532950125560630805298487231715195922608493311992325743367281759344796225655193302504946238988568908847034267627066592500754491578688645024220155601049012980598029663640764560187143876665002606267116359210633746996432153306584688007748110744079536667994758470873548803633435305737207763912213172480520640410814551314742572732194771143127720776300394330677595339764867929533100080539869992063138522127494553474457280099649507791225269510340295672605301035459008177173554177819464119698447707849279616813549719752117662700649818428454688733686686070791936596057236442301499968854652367162674122414923927807686500445536304132831572417861766991787316925155855252912594667156485965731966976625130588993509181668162891530755664790740708130299344090082382593352408006492210522078337620421279357265185466211317360213969126804803930811261609646175318702872521419940765868269226356306723138563436698433442241974512273638530543010824436431043797605705155984124117523882842476992421826476861389257747636780299763269771916984711468444463323018468693173758673614765312254141011903878143443880786628533028384634707659586645864896235650662849766481661274893785445065511469261250618286557891162)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32886730854116157514563312765433374896712696566501,319035490681676629395759820252673741543,41657524977320113908159717963498964063937754141419,265862476172014914599720371986606068460,186104251976636278052704415003095339759,43162096766047774152942870219264753,281816538684217463692261211692680352498,145238758131,36997412993723310739679069849522933,139865002743,265863855385792035113829416911774421752,265863855316467392913848121517423465209,40891804034948983438035269082419967,45110475893359959425771834543510279,140940972808,3971546201545971761162724938505,142012158730,139867362066,101210297107,696978714186180968258341735565271059174170,265862476152207873676006382408867255067,146525887744559887869451088973090253357246934422300,140939858717,265862476033365630199739766799394673439,45515906152365159449172146427663137,43650142401897039155247632450917154,146314007331,43812540278438790198256112732476196,43567507215594198805125342282715942,303082807254481255116275158327312519975,143087342376,143085310761,3347527697054309484932488565546,41864161151126604925427148408230699,2482854357434467581172826530653520412283692,265862476152228425857607645678338052910,147384406833,4318229862674610502618921440050,249914984625695158819220811248368882484,265862476172035466486209758873743004470,42837716812101885105776616469959479,319035490404370804974719485047160705851,38944762012251705215302598703190856,265862476152228425414939831104837260105,42350800381901707335984980167824202,337644682622688420911639707092166513484,329669314529129430709121967186045834061,329669314647975301553125222643238703950,42918232394773811676058716882441041,265862394982955375893460911582316335957,22554891247293665023339122888119128,284473939723086812436538625628543783769,249914984625692740376979467482219418458,265863855316467392913848121516618158939,265862475864986437616253342092771201885,329669314529127008577802020258118636382,329668097554835395487816211103621845856,329668097495405808464797269927268979553,281815159004980933183323050765439996770,138793685859,329668097535019889721929438724040954726,265865153450082596620216333023775822695,61029136355856197091631371887538733053309468155211085913570920244912091192923842090503674288213434222087176819560,61029136355856197024853252542794980824114981365059308245661017534123232105473103633770313285610017821543247221609,534427440467402963736653522127241545523824754312155259863735491519716793133573713761430368095274371399722914172474219,70047539875951836297501567326594163226407169086255622059609730150321602897775985492388174723268410837647765902189,58023001849905690493154717876895687913338188803673847287105460597575618755899681684714081791000987539984047248238,61630363257046298531470268665373890984144731651166128751170437451128166413405549649961032867498067229565996077935,7413149768708636031699633670200745439947686002894089437858029103951242198367410459078453101871027070626272112,296525085796580175067111925320409899980070011362536047299439215083564769623200301351560301499346977560815868791321900783618855793,20743062244046469370652219478298627878748532936102038906199804078554434798953282463806522631824972658070791125557077715555186,7963589436820193584809504779089110810547789765400861644497090354791793129001199429117980545078346475383133043,3050424501049698372594479272820,334986226591490000208748882253810766709,40242836246227191659959081829176183,30911897677449162782012993228084105,816262669177600886226581901632306190632388694752429163076148269967,904925508875565921838334188235215916855367227383237842393149960630934997793089178798076935160505823237008,145237709713,184168743150449764029975468500158152892448000119701,145237971862,133428188056,147386045337,122688148378,146312434587,265863855356060921989595210821954704284,30507200271690417942902501638149022,186107578935543724132006104037534733216,4991675297235271593199790232481,11182284813075556605964545660575170697285347266140484146083,1611705573869967105698885752560502811300775,56226414581983599498160,30912303818500688910586557763949494,40891804031324567594826765564154808,84776373077103231986465578079568327562106046518204,34076795542902018729951588998321087,65237724666431025846759463150298040226885515348453580673578195507913677409520540991043989293496696989548393108416,284473939554712459541097564549319791554,284473939604236106184404827827779015620,284473939604236106184404764054225556422,196739374185465904240951760203689399240,24826828186438632118836909507679178,196739374185455023465907422772567741387,196739374185465904240987789000708428749,249914984615784381850354494976449844176,146311648209,196739374185455022727911539234283033555,148457952212,30507200271690417996945696361288662,329669314529127012709926804134576002007,196739374185465904240951760208252802008,145236399066,146310075355,281815159004983351034890149853662548956,81320544271022116113818365397045911224904959688844380404521787035175132285036597443873975854977893074060842210270,303082807254484882484119864774075093983,148459787232,319035490681676628510171989515533554657,83124224974592420032837486495380122061929483886405970065224986501311868816324616728454096685737395437989368271843,26612502229794678671862617197515749,81470850996319641440403292155240428794657003371974512876247053657353193662643932384255652590874518271054886048742,2613536743550582246417854452628574393373672,147387618281,149533529066,3228670945582637651057015198699,1524593286639964284574687585481488823751662,24502240267035117713557344344019952,148461097969,265862476112593792714022118791179670514,149534315507,303081509170366727872543827391292904437,265863855316467392914352535669999932406,2482854357028740152473763949927351749710839,303082807254484881893733980223261905913,2177945404152109054947954768107927327216634,24016036887874255726649669692134395,2700651024622608480868969384942470551835644,1851276981682246885505240055217591851062270,150606222335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 97337762342063738799556531763928651380021843589493109068391297801807145723232784211359761495274905777745475143497979834827047940423279129558566296997994040328628849643914907774675625904742018480020970816561284873876828373157840073785694992092637490064159650711608659699531520449292418249203017295487980679991867280411379439414976166838455175190740844348689669625374347736467297467955659300565732994901386249157363183219979434497637726161581550018737073059400687802537296742751634952324858665000809238612248245684850918071829158388875748931380803891848371806870903540628186148201407028802033882916693631531125353355294485818115402351861094095612199079133544937129674219536761244067830879641602910143998308830133876249461727560427398705598040862320257393761631739824458263095245622685029580608697235527747352484423757307853064359668846578706430355767013842242439583125175293321010554958630438084523958688879115859112948248557740858683417740926474997839999409469232510774023059072596910614623556573759346225921006583880699233548922985078978937687577623120380229415095224677283420521304325363003544065942615420994245903690119997046705328114517135074401975133698092382141143861055773991723684653933079452515704904460327852676567995570608542584062560935115650985575347539351058423243310155102795244036432372244320733116330707394888479143696691341902350603099744404997012416271295527953461303021301971032012171961206652127426123836549935069911321041004654423164502046798851902101859412967677426485822875138440766443609957797900541942929166017101035421421996229148321988061258705282693239770472893050804242546049906634713526789957070858288504446246389857329153193056591549908734377372026885832787444319603023181196461478419523502967898114587550930764411916563530568157474507387669095786341436608700917315359385030074763238264790952653763849216105046079399598697412787855089777601980044411406984276201453047001123445329106829735759369912831224858326537991727479684091848793168492426819285593357926284148146681636043471762401123209125305519675166013808069410499954354835135913362308898481148122383221212699659328864769790642974540009419601470054198891317004690575456471834988730391759940245155862937187383356143387870621850663797768149320189021042187766885717032930127740268173993439397254443762358186550405084365513920775451561428582906117714665214009060489606666388958082530174639486233686489769665406326196658184857964586913949001579494084002277339568040534823583701671842072216639921983689878807745038009386965457735262903904686686268349671589374561611397739558315301032743901438985769752442752180823337825811864306972472190796496349507564109775327570026925814755705891142508081971447821653107147579457176741264282644011447776042464480358480096272161576456481745316235822159348412852637324442774934150156937741185774307263922951422185015990466625272663468828810890457511179565857527152825634353983459290350157485107806621781812397210887803439487419776588761319905925768740477700034257369749799710717641760928910622850078347333142338956088214305400558994029720177085579784850683698365391733345915076619347094502391508132418509189950822700481839551699490943655073867468691110571936837798555648899274798015556044048790278045715963106285103816882335780247016373750488326069081887637536224866214443205452841173791323761876876971394181693836772922775507273174291440475828)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [45516262685145530513867681840501761,2891948832027248034652402881538,2177945403989849778118741404711951270417412,32453905637567794908869738300445701,265862475864986437616289366491743654919,38944762012251852807179409755640840,150605435913,4991675297234983329838289687564,30505982130226771147785024806065166,42837340469862738669863241236419604,43486615319706200879726026239841306,82372691348104793600190161296217315609926759923124409849257231311700636523217771422632422421232344414744045786144,82973918249294894906529868328995385888934934655644939736158297800412882033647111184159129364818845202720221140003,44461537766838092801243170870268964,45434994447018386152554990564086823,138791064616,138790278185,138790016043,138790802476,138791195693,138791851054,138792375343,41944676733798531495709248820712496,41944914447302065171209562179834929,41945152189828673927506035142104114,139864478772,139864740917,139864937526,139866051639,42269195287456958222492404841288760,42269433000960491897992718200411193,42269670743487100654289191162680378,145236661307,145238496316,145239282749,145240069182,145239020607,145236923456,145237578818,145237840963,145238889540,145239807045,81320544271022116314095673988855692621662454141213482547180364956454206879966426839960685269955968035785738916934,43893531317140859200334999466349639,146311124040,146313745481,146311386186,146310599755,81921771172212217420158072429823981503913134421364910291422853523887377795465937205400682798564393862037017564236,81921771172212217620435381021633762900670628873734012434081431445166452390395766601487392213542468823761914270797,44218049870799285927118155486925902,140938351695,140937827408,140939793489,140938744914,140940448851,140940842068,42593713841115384949275560861865045,42594189297145527381072347183256662,142012093527,142012290136,142011176026,142011962459,142012027996,142012224605,142013142110,142013404255,42918707850803954107855503203832929,143085245540,143086883941,143087146086,143087211623,143087277160,43242750948432238402841872903017577,144159052906,144159577195,43567269502090665129625028923593836,147384865901,147386569838,147385390191,147384996976,147384341617,147385324658,147387094131,82522998073402318726497779462602051782921309153885440178323920012599623305895276966927389742150894650013192918132,44542568424457712653901311507502197,148457886838,148458738807,148459918457,148459983994,44867086978116139380684467528078459,149531694204,83725451875782521339177193528158192340937658618926499952126052990024114326753956489980803629323896225965543625853,83725451875782521539454502119967973737695153071295602094784630911303188921683785886067513044301971187690440332414,150606353535,84326678776972622645516900560936262619945833351447029839027119478736359837183296251507510572910397013941718979712,42269848960903835281478738002482306,42918886068220688735045050043634819,43243404621879115461828206064211076,41945350216704183943947613135672453,43243424431337890851080237217977478,42188679704785031652210304428807303,42513198258443458378993460449383560,10385237520852339916978208663147657,13225398790770446286813629592376458,10385257331520041161886863639712907,15821547220037860101078877756986508,95714800934034795188991086548042126477,164834657259547664938235198895631111310,167493113290731577941174981812963775631,120970132853948196774163433891803698320,42919836864209926086590033632040081,44217594224227918884573400583509138,44866631331544772338139712624661651,43893095480028267547037878207059092,44461220852975272587126889360790677,44785739406633699313910045381366934,44461240662433752828473741698602135,44137058832097216925039268753052825,44461577385755643651822424773629082,44786095939414070378605580794205339,45110614493072497105388736814781596,20771118853951321331077884498941086,170157898077591785017688683494341285023,170156843362579415745898321648043168928,170161305522405198498319906632558711969,170157411299761297377598508760310224034,170161630040958856925046689788579419299,7963589436820193592964114311548142641126805856003295101221078708964024464583980748653487909655811478146618533,2753282622960652468668520830118,65237724666431025913562024440202384521538879362727136814534862599633581881217100897809186617084328062685102052519,7449845746564477184037032701115567999671565936915415760933950225208995506948711192688436802760428980577342632,65237724666431025846759463150298040225076263954120515120084898867152928849313197480643355480380172239424750458026,70047539875951836364279683686791457442174412407702482196183617460388537800751126619126560112724582738186630960299,30506655569610208934435771281085612,904925508875565921838334188256926933587364014025157402082278943353423119917896784555475232161989535044781,34076795542902018729905407094002862,319035247015459189112688824700827079855,3327718239459457803828832244912,4991683760158820860556136420529,4991683760158820886948710454450,4991683760158784831759117456563,4991683760158820886944415487156,4734189810298395324043813131445,4654922961124831598195174479030,4654951976229946064833425904823,4654951976229964090230274462905,3763492480381300689683561190586,3684259481425906158219732587707,4318229862674610502622679536828,4318162162238362223233834030269,4318229862674610502622680061118,4318229862084260642467617576127,3783299521305050712456902415552,40891804018024022215632043527378113,2990996125904086208419263091907,2990996125904086208418188563652,34888101789465364865018655418029253,279156378920707607008699846504945423560,4892646137688395506226247963849,3387146613719590219267166639306,3387146614605033934805225116875,3387146614605051960198850876620,3387117599499919468166973691085,3387146614605051960202072102094,3050424501049698372590720652495,3050356800613450093205633242320,3050424501049698372594478748881,2891948832027175977058364953810,2911758290802637286683556648147,2674044785497858175912212894932,2753282622960706511864854680789,3050424500459348512439416788182,3030615042274309120559030015191,3387146614605051960202073674968,198068764460375793728817864608751654105,3565402728330794740662689600730,3565412400770423373424914339035,198068764460375793728781835811732690140,300424026853304950734035560866265568477,3882421773158037992859834127582,4971874301531059630702224676064,4971874301383395579727426819297,2654235326722504952678078092514,4833217761362263787724288038115,3723878398533908730527935632612,3723878398533908756916214699237,4674761433972263605541853205734,3723878398533872701730916668648,5031297842006212819711761978601,4952064842608042356492755145962,4258801487528998338446389351659,2990938095398691344568707126508,2990996125904086208419262305517,32453915531416555043027916178330862,40242687687380357632071464417498351,40242687682544654353612947718673648,41216391921714895130815393932154097,40891873363218994166107041290753266,3723878398533854687332407186675,30506001937267399695828636403504372,24016036887874255690620872673105141,3723878398533908730527130326262,85080409446551664247820373320918668535,17886460906318345687188849059581867842180748536,249914984615789220062894583661262017785,38944762012252295511121753501865210,329669071140214182609396199533116396795,265865153450103148359149781719745828092,329669314529127008577802057641513981181,265863855356081473728528659517924709630,284473939604244568222348151095381234943,32453885830527166342785339377587456,225985959678008653015776373916385318145,84776373126109209735063856481785886260521790346498,99641439108593858181950352691270949505376135584016666511021315,281815159173344405303521543441232434436,281815159173344405303593612030386640133,3941850149484205748954369037575,303082807254484881893175529471421453576,11182356648804034694504781857287661024129946358339140326666,2177945402285968904206640183897930548647179,35375028234414411902907121228453132,27586176753566502289896292148352271,364891908741540593091378091121184085264,10691886244383378458579215884379815318271153956802494207251,30506011840787713996911622384948501,186104252313355968737949532009231717656,291120890849837898483458291631384106265,196739374185455023465907422772568724762,82372691348104793600190161296217352686010958293470264810638642101340506572204658307620837711615786323491063698716,2482843722555667435134981601133584575632669,81320544271022116414220066297648352733929096617911237919182139441922305471234002206627234915923493818112086742302,307071221468006483743758749000073155872,339724980652056590427460899,41216391921714895419078755432961316,170160981429739182097645564734953231655,169927248696635096954930968069861365822751651672039845300400182499300979577775515874079864685228227888975397015912119542913013032,3836087548218650282393803440915119821295818026,329669071140206929202052464347744572716,18824324472458768444223765541557551,5568285395339049198177426098322726637963951489854841286730313960255952395940991815125435518327318128525757173586790028592,13630809339458528983141885960885555,249905248999732954981413646400721425716,30506011845625926320801134388352309,24795162489738342733111,32688935529758094538811727428121835529302147132619389282935631155489248574,281815159430835933474880638422035305792,32291963279431939499295178995471681,9266296650428613813081177014409573588410642778552196985070960104135652799925507518130602053581268478062597445,9119512739005249236338084477110240024199662619245426993151754418414889735855844490414120866182220434123101511,16815698448429446380224534760488753492738020686,15659525655501925509137795014301010,16815698448429446380224534760488786478623724888,780530556389898970324597854467780754350628202445397755175805987573011806076487637677328857411229380965929153295667489548530981208007787736569182,2384862338085310498431545312548874018821471,40891873363220765341770692582217056,2941483366530176263968804377958,1524566032273446794698076552054454414841191,265862476152207873676006382410477868392,81323810235453108332779397981083133006196938035868851536008588901779237587889510464323764729196509427276485596521,38133366589275865827159812097119594,34482394204079429426728637911274859,8550725082513651899936484825047785332296681202112119408713820490770085180755752721507346937727230739535205740,40891873363221060489675871935501677,1536580894217586740222280838425355602285061781084452951142376736386533869661377053396494396237682286239141755126546055379017008625837776331445616,2532112090337593679225158784035111922853558187702910466269030015920963767569680101048221462886557893986261630032936015221,307070978079091239922614695359291004279,2052698894058695823760063298294706249766268,32291804823107943934244924114015613,59179641270159104120190,2532112090337593676984047010154315345903964634521229098373995449917974734771001350285887474700460328208661798022660855168,35537218121318102842157424604059009,169927165903228677084382981966222459784509647120288344584243221171259697907226035389700117531957757322208092555141297110660519298,285803329997961643813541717330058843524,32535520577498810541148374779827590,36835133924361464179372770690438535,32688935521528964765106602718316313298420780237777224322290242489799513485,1611688953327247546187051095222266043143566,40891873363221060651805460668355983,175755920610967310222256269048404811150533945988500,40891873363220617767842298336122262,8825944916158520082851899402511572895777702300631887009313343046973363607716518434981158491384124346244109721,59976989278773519939036074325234197716872251136734671562192504607169491259724865305762588772635190062631513855386,24016036887874255834744861137048988,167497332467755364138630339294851765662,41216391921714747845126165756548511,142242000547817781380734565951855662497,42919242638477612669863699335615906,14604998903112259715620237341889956,2177964679743216948405753035524182314063269,19148843016445345784024781799429544,8385593181888426352622621790613572203144761822711577033555725989811074415507529351831714929186980214425621930,40891873368057206489992157663499691,34076706411218009645000869032334764,303084186705935610504063659309661427117,34238985495089327422093531833013678,40891873363220765539929082092590511,30506011848043777960030401059362224,14604949343200794073747356443743666,24989077518643758166356126262236595,1520705618576899636024408867811401691915327575013594549,30507170559920549075967700734055863,41216391921714895509150751201826232,9339688606140296101452723283059240370516132858205581981030562946996034331960339031988842647280792500032345530,289791500624495176968405524375828207035,37191879002803437999560,10973295250920563293667903035651091672306750924,7449845746564477175885406804540400218422834493782819002950292086198967853618075030870231271207510820194981325,289791500604684510005156503651548501454,30587577290922746492262432213407183,354244615838900884223001227105633670609,39025891684520515013292452289844692,346269247864191388985578384743951603158,12332576616512441276819301631890905,167496845224435240850021979135115990491,34076706411219190308679180481566172,11403624622676661979175276465588682338235953275705983120777919430844401013359825009189167764085624132489713151294125195342446129720694237,40242836246230734011422724123432415,171281835008677489563851959150423986758585430451931899079617519233599991566074967451237087894674286937217402097949898283937797600,20743062244046469370652219478298640106435189391959125219093477211393869369844044624268290895154921203785132288763713191777762,34076755928820761651832582408607203,7258737026429609426881171247595436216596208235148233250277,186104251986539797038605711113086735847,119644637841643720801884393238174111209,4460508412449091100293974130459481088507090411,39674790119581311752153971198858732,173312598944794974291052726383307956165767895300930395611213784967101643779420188457301921119213894084660474237534092601275291118,5358072899601013922925197596143,196741565438495168950199081530099504624,186104251986539797038821883895200617969,44715231907040337171958,55635704398676391728634,35537218124944732582975341588059644,16815589526833631979081236127545110438210541055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 24482002820944382133458524874504830967683218128436330615589669599869605544147719210438139751913977627640173067095943941667208780393293705113562474462709508536440535542516955219330312507325025202527931363134668340712230398852763661410245680838980574832065328882045156240282496645543781231896483727424917749560609028811080332204998813439125504318145245274328289707165937694724916318317524879947359532612326537457976184065577998917679874989001998546725978071734334220032052682337392590407690065678879718848010817067022864659784311501337386382399993710342062692797210500207112900281472635533966733284564797572651663034091879173127677388002332716488831998877788601618023835989112693674123977133130553773781440907627537751745445403394492116848457830723062903131354653370476488994600946783613483616602839792150002349146540171620801346475657284330897826901070037397184414225703839176346876831311741403003192597877412562025770679113454234256118114580523159590421264588414186644850625541936728224765610875480977729498664767236598103674689502539300671670265440340548880315992434172778841842883689093931133258977517379950822843112523595039102921433555268720011583641093799462607242266680409724839073599769670275870876283474103935870123929508824402790820335678248400341194575578620004931122223614259986205066442439358283917040510088910384521210073973105529624947577230572443708536325286448856314522130406305755246653196208883966005698144792584342928342049205747415374819224130812480867985973991411563489063125380791136419365843558507096629874502000784955456231666649315704129875926559160714720682554810919629870234330403183127478640506233383082926421568405761813379050968236926091647282927857400383338800169376585073303094591212095956505892932692354523448382409942534335775654242139442202459620261201242887909996688592516247550112914255040063415681905270637010880271192539069378934819932816928882914122349041561547518758151964339482566618267515543069502429957808035321213869927142580135992635134961451133331840666508765590318006800213626310568997348568900117048382007959104422447695631174543536018335857781454498194944186774552824754855824898044464161957177562884023556711546564442023270994490030468282701833523088263040839336997079813441393328301558231268399665370441012945178839286750674113271201164883798368079943513416806235797165467163200803707211833003544187995191070155774663264605464888654879136025682068929151298292521381035108178237001759272936447700395477497132062083294499579376208444648355116506765253702820388633526189861694613662903045207652326426217803594730840705151190833523637806792779890925450654574103474141468000350055906471384719023977634309666059585321721266041166289411983384846321982504321147139841762823082195146176142649878848631650384625013826389581454097359764628844352694218850426253247562287879883513777652237953645628625905439283856736280686897564199806727753671731543001027621997339969369451313205607150324712386286349134067132512041368336742223120366182347207351443263666467533251885824050213649279383264844044083344096336955751343535559781839275374760090991102032516045271064057961508748563318650718661794880965054131359262697953706746283433712816723713994824917947714873353627815667942592789193636216624964730450251580223619732195470017199907612720496585583864938843073492003551265212356407146770496966034991010655118754548258666698827540574894608365524836767269916938432030382020427406460375216927154696147789066482840613537566522521754281822461690909284987325280870029867831074923532258190482962317443922167749425915727485353912138061230501285940317673573854804902647005941689747444931888909670748105697396847988700967245814846036650029848860336984269291006137489650209572245556100966805193612450358269791275966632928833964613883955389273796998717247238494613832947093490299887507204816994629656242797453788329412958997424584897499088983448327787476559711583355604387953202873673992378496590651717390554824676699705906641410715193153705493024122340074625966673823744945809540379935948631467373452601552503227675786223261069937249930619209017805216872364538164118379326153138670816685517348573635079995377955999358532351155471000188319403141829688437126724435710481275648909526308789383324280299176491946376426795457826716986941503016238849465071258157878569519556093105500669913687606979444740068507839478821875377092525566986027514)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1403140792391085994507075249344593172119576170364767951071476998430962685731383269488573464795843470458298177732547087653637707634179,36601366995458328401415,30505982130226771093697846395573768,1329275418386623877951963201998976728156082737430324116433307307138104595517184586676758607203305482455814309517485618022998978183941184911676941,1077385854023256846051257243838081169100998442708083114738485927680945807492495838511523080900519506581006,2177955374092244187550528059554800274511377,167496683272188095479549585862881056274,36196909887277853401747061196339099118660890058903326086357326060005465041894568036079138366619504096779280858315660105717268,24989077542822864908519854834488853,16815698448433340652427142258928121605387294230,319035247015451934377179498607323125271,30506011848043777960028201499235865,21743495796511498496151558281074202,4318229863412426204780931192349,329669314529122173022097551713954698783,186104251986515618079329415779473167904,1043789682890597937502792370992438034207112296988438824956786171335846161382215724872574020187899740395042,40891873363220765053507331081672227,82973954967674572904549692199109640233446125160159301192261264158535814682289184216050492912067739690496285578789,34076706411221699210003795077600807,265862476033328148629048984453708781097,2613538739339776394350457057030856751715883,82372691348104793600190161296217352678773952716138002596665455538297512331375284266018302459149687322996493096494,44461240682989918998534319831029296,2532112090337630388641483078246116991210866175536706814180370505517935398750776880263557293887461417623083643409986065969,218009618266481635195227166917913646642,1392044021322834714254794490428304308819981530497775423398624074817163667071558356032348027846640324861344570657475512335480060483124,319035247015451933934385583244255958581,3783414369405650202001242265143,3783443397644864483310413223480,348278099692785807195385091746758465082,380176407275923842260080016913644009504578146004178494,30992779767755925355850484384503361,1225164746632249127050769015732229425075781,319035490404372015228848794768568751686,30830530399283615123786943664920135,319035490404372015081094682800634730056,291379607488858232808019530,40891873363218994148061856455693901,3050387024349290319090063382095,4549820300882783025811615125787954563738867281,30506011840787713942842038577436242,30830530399284353119650682955798100,291120890849837897745372305292482319957,249910522426246831590897836140957570646,24826887607559927467199165157152344,2482857681396932593296603055000183994848857,329669071140206928759258548984677406298,379785911385672973915854352744043181016557797233212071203874614905802455865639971014486250958736327366292804448305596293898671708,1377623212093587274734823878118701688952414,24989077542822864908519857249752671,922001469096855256270232323756314598738918781214922337,329669071140206931710809658372243592802,281815159173344405303521543444453660259,319035490562834385624435375843436402276,379785911385672973915854352744042947388893216753858657533300005308661015695706037655501297350245297119552965618600409238547306093,36223061010232407834512917605811307397071879480182434233631369806875825778,337644682622688424010962953846663059059,337644682622688424011053025839210468980,40891873363220765341790485939492469,26612502210451127562158214848222839,329669314529118549048597859022709200533,1377623212093557549660720535459587714193048,2613538739664294948008883855871606810220185,111667484381016654225533169952310957724,265862476152228425857607645679952598686,1392043343079249322675566203548008486968749296465374903080084520800900536164340127335726546597748122448066543510155731108543787538079,329669314529129430118718006656287381152,40891873368057206742228921168336545,30992789678529794718725444279932578,319035490404374433523083748017005663908,329669314647975301553089130066223830695,112549274669588176191760116055512861683741614479017,281815159004974888111430989679873496746,6154882267792998118155890910144099388672193548376363833006,329668097535028354859142040314178967217,30506011840789780032247877854729912,303082807254481255116275211106286573241,281815159173344406041517418174297151162,281815159004974887520666802760361187004,319035490404374433523065733618496181949,20743072350663914903929873972206493647325438664860112917401386794160573084209567971121347737888656663632929075108234081179327,42594377415664429468136459911403200,40891843652660117352268318253946561,291120890849837898482719613321364575939,36672854840491326993900825301063364,41216362200273177183299364752070341,904925508875565926314668363705265759542070891038885522584470423978291188431903712647223019540265794901702,30506011840789780032221487159350983,148867974354806795899120547383394315859355012051692159026167013933136440707978412161254232921170207101889521735836340863662100639319110817480,41216391921714895509150747980109513,24502408681282565147809607997396682,6154882267793176535007180240763900692871737602283646588620,3114405128404368115794575498863618333190184312272526317261,24988770503469386293985801596606158,319035490681676628510171963126449182431,690804152540959724712074477914192737366059364981611173798030894157922556121912428559896414106804108252846362596579041,35375028240459041073037861139912418,289792069037106485732038583119149930211,148867974354806795899120547383394315859355012051692159026167013936755274807430781989612350668803616903963899061946375772682126670243410581221,3387273555357886358414428935915,40891873363221060705868451164198637,2991065041759606170366186559215,102052336142539954041908563716643762164408726757334972428719857,5387822153402547616185897654002,2177966009133472012568690941952080027850608,562241828791708734750440973155644089881718824696611669023920751344249206399553597541666015159004136839067,291120891097433160043116058959354206109,319032975336058723818460623923826431903,249910522465864539920636756203629746080,2177945404801146180400909287307710673983393,2504626447310326682859390515786985742145442,265865153628345960063431576791345010596,265865153628366514163547994210236143527,171281835008671330595072442557031283515117256334479005655497312213999203437810191485147057816501643742842944157595489594970838953,265863855375867962913309200399693518762,7798457536194968045650251580478103559199972387530947643386700605171920789272886322792368528578329476799240108,1131139727835524147104635858571723831775917934641714703576085666104076812400819701200664140739038077360045,21156323113378292760138271990080923852572621505794638987187946682489559299557497496956429613687114079266679993409919439181742,8055329381185856054950663520751937296569187666317795129245310555183256151394796621296210606526663553693358000,11182446443465256829501446337202161484937215855299666220981,40242836246230733434821234062301110,12261401131024442726365009932327635645367386540719343671224,359575808599543982916462821182706620345,3387146614605033941402294884283,265863855316467392913848112689118091196,319035490404372015081022607610384226238,904925508875565921838334188243357658598252430952119543593148448649021847094576780884375300386130032170943,30506011840787713942824443169249216,281815159173344406336665323354186848193,14605058330278774511948778470381506,269415772397458143863466829732639541073837354066745284,186104251986539797038443574929431730119,27747594231169296796691102863398856,309095714189263388739639101841160084303801514352796065309500487896937149552423583462496595555414436641064166994581451,24989077512599129068274180000225229,2853011780385303424781479387309118018885582,1197407569992621785689112292567488747671805865836943312,40242836246231324739646833957541842,329669314529127012709908721558024099795,30506001937267399695828636403013588,30505982130226771093715440998553557,30505982130226771093715440998062038,20991059121180730812257293794114807011849088431560615021135292570949675596643453412014202414484637787441737255144075663874008,169927165953674328784163252392358791043961850070395388982275045732280047727782602715434085428805243050130309600589964392087525338,281815159094116243527199037386030061532,30506011840789337310394512240809950,186104251986542214890082795387124684767,30506011848043778176200975827376097,24989127060424436323730850799294434,6780123519067495586260375909087527708708313063,42920034939440992859838513854650345,30921872737681517827215728850833937265437358264468248197789184503629060074,284473939723092858836524129850534270955,4199315081582879372452476131310,343611360027678467343618696126251767792,329668097525124832036209916869822912497,41216362200273177183299364751841266,30505982130228837183121280275847155,329669314647975300667699495114605336565,319035490642062547843209503895595259894,1393495741976782271151339518465930257994422417093415107152149274211654683482260160975395198975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4744218898877187250639528136957782451168529999262920007562686550413761951956383659117027386073420662623800079867875759510895433061218620139097828124151647505757615647281809289670112880847757904566319659523960097552665124436923873642284020449401843553788916407859717275699246324537429146702293028303039269121691279716254243204492620467801025125770280653010753471518925800716228363857442074682461101194998059731794373244475149834092554532486025871483577937909986626404043349697096092438237261588434330573716270422631883887109040180815149331700130644943987391240540492849819194762665388928441743863819789558402651052524497863945361786827965551131745868572577748523049000495472850393617297791945273931105734246086468888430325487431910305163010523665988357413110805813204497701475909117790866996201506304062651699633003780733674492804986564996019671133966812733181460194293230793285870750884228655339786138633835299844226040335235087037094878644189299886811120840083994574681008511329189843806020801384176699581693791434959600639253453509263299863349077757859106039167654894465091411636773623393826050693627692721824861759275127771511914464282926876654374299189564383737623671914076949052741531683878818635221174761043261818305273085932562202939929348004435068707419150268841095272258166595667551086992759376724168341444372758375366752975394222227075986040557444257834973240530135681204016183665599886337939099872751154723634265317387036934382236049289481132355003107226786245238622460901984801558682107234511647178892487981119657502534476835347160845436493826747879120567648567338383552095437902599127082628802111422170513380349178717939644477343363239197368093055687334362681896548553816503503155045143870061933348346105873760282972118193764288055067342093707599231603245754448637850643984351917623492667619812647271570178624546313235305335649078360396251246948609143882048444566302330955931652416467927698311990396680848546093341573553243913199805285026698301818591623450674645980839493311061649529052407787674235987179833831489211034832416562872538735785553662732878369939720343656393316503832562374727970836038957717843479412425544972910888298745109420281690802216578695212048836650980279654029311246883378693459818669676083677855227469633482738027869806207476103471478273660689414043324764642990666520118355509510393960616584644366006765956528017208196352235754702389513151480577085603819849336820118455292727880795357313920251647889193356151644013842983568844941195038881089192827751354298524927655522538855273601863150991393914937109790792200488299607705354610074156602961843528032963297033816508166601257527375692858811481409947225802189139952468409942016915139194582759985997675981322923020936891299421924577906591451492827840822345418748734611993277831711434452890757812324937061281065755930267793329754251495790798755045250155550000731177416636290156934683951844632029262789277578043434477122641756214189190053575022941104525577357081489215371654889595375835805296262799978182649853903204424444382532730287678478363787825831328628527983980763638018572992339606817626068193046933341536021039768773256945183135204774294782841501282276713518759604755234357485359308544970796101254765212039796085024966749963860031669764230781534931438839365211837956183891195790971261010043411508592781751928769863509121685590537769060607388757888508320792500714145998134392312757596762912351717441545276288214742134473317775571266606835887483952992705632896688340035420858768207124767624194823336110340928430566449763490)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [93515916624097415070418240317215719964390717571942574437334022917821681488718435692674451482586748936,41216362200273177273371357299480585,4318229862674610502622675376138,38944762012252443229196128323901451,4318240752009160271838340323341,30830530399283615249887734573471758,329669071140206928759114396404884707346,5031294213900534324130001360915,30506011840789484884316310222444565,265862476172014912385840847372339910678,11062487347334487942603347811156493484757686295,40242806535669791108290323269818395,30506011840789780320482652052035613,369545018587740310148280724233217185824,2858456298256038507907365901228752038336545,34401264537855543892709526683785250,111694356726952357050524868476478726563518772828352640066263076,186104252313355968738111676993543247909,289792231365707957145383270091511175206,34725822705595227751661480550209575,4398391811676461170875068322883848728631133024652041208994408749801976999694872977504079179495874177111643212513345116201,112548115542683681642080386032633583068787452942381,2177945402286038239729172541724987471960110,2177945403665479785727509642845373094959153,27747594209408632025608978745202739,2532112090337630388641483078246116991210866175536706814185307019189899016877241787811229345402409625219984383000031893556,1508710343888484468927400605770832959914422920896256054,5458375943586420791,6791441433288087608,951960148461299810260040476126248289526186294862942740784086538026973462706406825570193941277309508098105,1140098706804235363946865627693997608888404516630653301715685622507931979885540344982187650712124505823290,127415732774731193542776869282107289915470786488744472610162481747570455119750133589578946279670650939,65237724666431025913562024440202384521538658506844039516493664687445989016402622462322077164714562861909940475964,4159765080920656583240406112317,2297891170954439494140212549694,1663917155695621200561049802815,1339513580434639072724848902932259241924672,359067793765890657222760513,909404998359921530259449072819873073537943663791774451061035608924121038840766284199113895509723237685314,4159752987235241874657971902532,4991675295168948024369145944133,23690844888787910067430565584410695,23853123972658047252902510973786184,21905774882800077508576728058009673,22554891247294107817265478655645770,198068764460375793728817864613315057741,23690844888787910139488159622338638,283144549685900096117675134959415007311,26449272401930184010181749831211088,18824324433768419273541642602256465,4991680133381109779898933352530,3723874771756197643273661880403,3050424501787514074752730404948,4991680133381362016662438189142,38944732301690909958125396318754903,32454242386275208689749951162652760,38944613459448024149449728915937369,5031294214638314015085836277850,2183405872272065195809555028711560954779739,32454083905771664273469045863880797,5159816296010221388152397011038,5278658539781617894542712936543,5120204632899912386988392814688,5278660957928441062175480715361,5427433809428478125151754262626,5556140887739887628072771786852,1393956762541558138892681223561215836952677,5358043881839388128300522248294,37484279964356112486494038563166311,5476883707463961467058070394984,5397655544949697129464526444649,5239044458524485725745940961386,5239102497590665219607001962603,5467009204911340248280034842732,2052697564505547653836002778340392372901997,20446451717255293473953898838628462,2052684268412308591196439956953730719520879,2052697564506023028860735139029302324074609,44461240682990362260824044144728178,40891804032532165248837301326059635,30506011840789780032221489575270516,34888101806391802223330528531617909,24989077542823602778282805631817848,291120891097436786820574902846878324857,24989077518644348462157684579407994,3723878398533854649948206536827,40242806535669791162333526314457212,281815159173355286816561764410370300030,281815159173355286373893949836869507199,827651796761168894807174739500409200842881,40242687686172464830151351525185666,184168743150449764029975468500600982836608086251651,32887667528986589827083353238847600211146114701444,1365044731868317484070000773584248228087702372921481349,46359081923506520595184525879557909749676083063881008276232934291104825412240812199488305555825241713724196704581384088426630,922001469096855259593302313218604280998436431915784327,1496753067752007168745728751504838335616136048305772681,95279608934313839150951886531561174423632741537462828885420320921216961023662243531236136119831683914437465228733172663708096188073407256714,162265065721023422601558008056515713886240295060815658902196527972932083467773898967894179048508531983837056683668096710691850434080034363532,1113221769898101713420176320327176277550944770663837507296885753296366477431378413637617120792865220434062,1023631980210989544997878629104438506426078950774451525900886189257814802584171975822382021062000935803023,983316574851789069207844668054206509419889331824227834272686385440466548902929078805526226183112007719056,3030625928657217708396455762065,24826798475877689269710310049159314,27422946905149826026989548906584211,2654235326575021078678824130708,38944692687610538143571344817658005,38944732301691795347797735627561110,40242806535670676552005861328296087,5659067617615542064841861069253452402783565204703211004918207122340327233983081261531114152814298446843098260252485851288,1520698310934886722276724148550368777266318410611955865,460771810079832627041093502857336901650322994166656150652374325402,24016007217213620471101816301688988,1392043343079249322675265388267294937534331550909772226805635926785262290482177722793784390086824197215004518748034384293921682462887,107069113233770075964653986292522145887922977118101515521857705,30506001942105611731507565880416426,65237724673150260140095437071874711363243991341208976008197613292145956319293998075862560000857195341724761823403,2613538737392645261733671389052576612751532,319035490404370806155329021205692815533,265862395022569457150593067184948779182,1524593286639964308753499125677052647446704,12489468204157183795475098122305209310896199857,40891873363221060687834253123819698,2858440342732628243109852648782449954887859,23853123972658047252902515537189044,45600675622578395650232,4734152332860045432391905286329,30505982130228837129034101865355450,3783433726238307566279163058364,35374939041075628631368500943395005,281815159173355286816489700222483830974,319032975355870601331167012330057799872,2613518133952993073985524102247722199849153,196744648216124740953546574380654663875,89615337097041408796441883471356641012699329364526209219105637261508826485052162358614138700450489019802179240909741551578608658075930566888100670314705,303082807343625028236126541080311371987,36997413005813602061590875504646357,30505982130228837165106881766365398,45110337235604518355628173731928281,3723877189607530627757351016669,249910522426229902497010236862789359841,265865153390682024259572017104729676003,329669314529125799651982443004286212324,329669314529122173022133543128115189989,32453885800301659398955601280637158,24989127060425174265551396977383659,265862476152228424824644020745326303469,5218913427593462513109308766714880529023473902,319034922496905530538442114549614123248,281816538377208335130078524237524769010,35375028240459041000980267101985011,348268039597815355338288729511734614260,1392044021322864979921104709388244291310828306827518485412855288454645749797880025521739881896755887325374957605095357320593202583797,2177964679743216948405753035524183924676865,38944692687609505252004010407237891,666177898668213175204400077851602978686003339247994263892084093921984518734399202670258162119820683853686679896430852,82973954967674572904561914414967647147249858742790159130987628007756687459481985793145668480191532585547921987849,186107578935593293485531795933704231179,24016680692862766306410236666452237,38944762012252443247208327810128144,1392044021322794364137673651769982389952505235173153637369483634425684823523400039587477477153058626659462408729812587177112607234321,2562385146628507179229532991715473844555180124130521396916562736743367862447103252375201064884011419011790972225562188053,38944732301690909904082197569083671,1524593286639974212273813913129007712573720,291120890879548459426307418228157782351,780530556389898970324845750456077097575235170685910044315741639329123411533719380975556759582942997720613599249582382780348827912517171495934288,353584951580955029456525739244800514386,5149810593472929868547022669177525551529226300365972936245840781252948,4605902983247370948440857683855200463289152360632366083891416969773421346785080609472577598510605891880982875,1524593286639974212273813408719248619116892,3774710146315540665437838279179016467800960941675705250333378832603485,348931598722219786935161185063677270367,40242836246231619887547615263856993,319034273459790960130052846059988719970,2177954044864535649456533536978813642348899,348265037206904216298512341443082000741,366887697935680064393962976275827005798,1524593286639974214691665047944108922083687,265862232476082076342284162620258261353,1269244030291959327686967436775906578484686077534148971,351586159847331052477193612985072982381,225985959915699185630443360807448385902,21410109344696080247808240638250131889941649775,1851276983873034328416250214007289070360944,281815159173355286669041855016759204216,3723877189607836876930057804153,4605885061461677955075612452217020892824417676919248694545453304278404550222332238446188066501846704286964208,4605885061461677955075612452217020892824417676919248694545451111892084188327732824762039102851633974383581693,319035490681676628362598036925857143294,319035490681695972651577497678982945279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1190364970748327994868256996609129615172233774540243836178650119512581956440868621163239338211747216700940950937419374115144428638955442486824947868384142966980745299007039267017196232597115118177768433824704134749997125742802208646718185392307636911164952581325476810501571913718557722300354415276185534598422533263378342694148273574709546675526213018322892281861543789529669230353053068070874354910635065208009193053121759272463727561780174635454262024395338378357327516762958854665852259698748921695092724700855418403439764913597785066184083775180188990322933136697949007410291751533300511865553922515915558217624308789315256864867643466527501100134621817002649834357812754207960273374343631882663697053886905339571053618883244286501913676328914298278902650291366041009717209270037567381798455417483552900213379784990856373209454827292508712448576356206343445863973472418965306378956279474002536129754649107247763907514870874502685640941620148539666562658134490935220086967534151700713129966606344275432541108142303183344892067223433887558142135016387812793889997055245994839521219060889211318973132221078008153837181508846418570501791246222011285760626426708325977569528678612139160163732402957450054538177394326741672305092292988233975881870968803028338278954048894665652411889782059608350553189139025352741447882452942305178885479238871950194261575253044227836156710832948974474100980227353599670634759300300681448231939367171449964150845202144087258580452779635190671344242490061247588838496353473779872859630080341054428907307999666292119498151965946161640648951169907545708319947679481529300569001068081533277407804581265639822730725748337360273128440398681479527654633942460161074993483960315657971655529930327507169414850351035243646296268491605218318942707796065691946059203050549627748520642042230564602542258370179726279421120423408988404140519878533662138373969022479819889486782246059534652600324757455530442780228323331455270358449479394563713904445782855463648190091425987350880872015978269084459663543420828219183832830595347805678220244240692120322726882383940573260057320523004960455372168868955106166229674875038986506066091072056110527616659313693527142795929600445371978874136884830793291478255159575791913925871661436315114350559880912926126162162564340583796391254198626621936325338807465079181009001311002045506325356127691034471926303850657673520481268835019575545967061412379821920329427835393928298980540844761515143810235743944988958011426873880588339603639398783516198123416534917502746391340166935259275908867152474438129411244917887442503344559265165818853806274606742946884161012515277528517653539133972564698757172148971162069358190718102331996113053120824115265214064454101131536045000307910700810131591753115243424996490710842034016484029317031106390510000043670625883875198043230969723089513791073662619749839000251770951556711846140336445259341324592320069088036123786339029673096591684384301516920409449087748044625103199252845637357061583482028286239451699215270547366847940598253300435419156389025790486910564906140272227006967614725173834697238118463043571744335883480121719394527235509095357057668669465342794293505748243739796251588534877019293418438588518783307212560940553652715090613989464802045746247290925243516909122889318762551977971525332206468311576664338119279010522698663046914278870129393549131401059674976075780285642130996206002742579483833804675551301826695947469875392978589858711661628095566935618251150431361381079520910025773503980648699566987541616227232025515661010793467861148936225090250923659971244709010791677145478215128181330421181388542821990105245819241033091152235169408592983833909137832533319432258428071939017934753)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [319035247173919140771102373584718273024,562241828791708734750440973171023058206105673452056725408380262682139183145475189871105620460056493529616,30506011845625926320801136804272659,24989127060425174265551393219451413,356243407532905944832218536410596055575,249910522485671580254054933223639652888,380174945595902327840399768158185431803510798655003161,43812263020971992112173861098854938,34888131516952745072457126110599707,24989166674506431271601809581021724,36835302284206806991090156971334173,329669314529122173022133580511510534686,329669314529127012709926773347981990432,289792231365707957145473342084058585633,3039019297355357881073134967359547886389830169489892070138703189646334200950645069352566347192624212810387845093340108816050871704099,16226957768730665740421124818311727,24502408677655787688965722352327218,1393958760278071587540804192416955302025784,5909976340443917542420293184788708812340355308349266074174,2504635087292190342452736448408576963516991,721432658745595373882514107473481866797364054684342857,1225164746632467034721714374999223579712109,396611798474068551750986219417274030341372973915222672745144523384,98208112343199224294374047869451150268168186699214319044112035335211399036692755813438688230460250012656329099911991999916974467620644378327650385631875,48414526210852510768006950322363239986562634938611831073938053,171281835008671330595072442557031283502892553435331220030297626908669908249656118014370957531442078452998225931145094302353431187,12162782652464525098314664879421233575743419268890211261076,41468604950067456088725,9119512739005249236338084416120228066470389080239557091854400292383880985840475968604967157260427496142248600,82973954967674572904561914414967647151775747927161539240235843512003469670181325012736121167604909470546548333210,8825944916158520082851899341521560938048428761626017108015988920942354857701149913172004782462331408263256734,96426091393335332662711664700949236243355867500698652025297583,329679131215370339987644606066164505264,24792130941724960906363938792053162629396116999319600118972853140580322411164846422603931701609126884616529348075442569058995,1513660381019859336289918784786454227819190,24792130941724960906363938792053162629396116999319600118972853140580322411164846422603934360470826074897634623825016420145847,225985959915726990924330552475307875000,1712155740709931911398481907131514858595961567795993712496867908098747,751328401830199965595201289394025873053751355124292284,319035490404372014933574755810274187965,2700648366166577292117311417272719470172900,11770763109538093678408134901956680582491259438317898832614,9809162813379557750034306325568640903128455022526480259816,383165542741449534703494916543023989431546056927091434,2532112091390016018698819291769520085870490297432757032936317121663055738263458491893697167330996608507513958878748449520,309095714189263387098967385772538553581712421759569799624428441174956030660516865153358168921350443071910361186802421,2783027041501647588781717527303,319035247173919140771102373580691741449,22087637474679894032671530502407671975229070163190126532520705275107318585,98208112346251529231430415802575274676567946995953312799848826608648687795731233766519630098866903121110397075361398997776268945008035144720932938029906,751328401830303414092227759957897941909822493971520385,1005820050748408631878374614772009533527290992633584539,2532112090337795525023238059261607814986290125113076231785715896613064448263530677276306887425696381559275505416841304988,1372182016887044925947309922495178231978911,49419328403072282208567310603265730013802261727144755316071328,24989077512599129068282976093248418,87584989722538481366932112056698429869931892022153883202886565,2532112090638445667114741057957781850474224767697689274384979954804987382575785276256770696720819615109078019903424928693,175401249777137180528676739636844201035943677795255,82372728066484471598222207382189576872767573194641009353334777023291224159751985251209414224018408682570372979641,319035247015450725451359883978148420538,42919242638477612525739710871673787,9390984925132980559957220424904459273977089400088507144387252782767774734149736406386406285802329791719041505034152177287502343388716256860970261443,50624581027007472959886842249680989676094289540593778602286049,416362072330710116815801913538503877785216289340834946602705296362,76931672767595962900707036068667597610602694965992099338228417892634623275239464836692022925024210437521024641951192883173275953163497108059897383197693,757356369883338597487885337058618295866629754481679359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 189792763052843244424246203993742875202852757335817235013420849939805896343876567664481524043539916921262917569972575690305074972521918866833681550555079277133923148149233805876064235591725956947424807638954528643564369588781223128242604047760595937801489318560052957969332900845945598519712709693495445776398226586856299466090330770495210487701594891653369510483605873932579856368969217795504815539965123910046336505239174567007906649316111213468461934108601427097998713612993975955289153017359572398301155476220908888617789645202003111178383382257947918667415637788033200162752916282310896971987656543948135233050893844264378270164773845598162016977657505438521254388211690985895921962477987307205513893959966465881953408885915517279841973034937177918475885642362751014700899165950474335866169073420743464290793683653976406089928619895972136851658280111260252636668152157888352664904534912134395567444900975729272029048127786063042657985426175261642657575578820320148320224639278550922691307572381203410598261987395898304560080087995536070708066088327315904265292014015906031974037191604153863913551807429747397596441489669926515431635009989954018827652366526736227439524930583338922445152682366302364431930577711573060825314973664036828140265639649747249283884995084332583204490873358311397803480488104995819503500476917834020544360798704893592142746498395902116791050541943441501101940243036814038443081534683933944344581544424366906034922419774849685351396312084132187340274446759841013684601445467041281327242300401028896253472587811159556051416744637581714590272281502490421629814514835731493067575819782909908179028336415382285263190419145922875043419696271420563744785586679742330630597148490060796289130264132890811911948531499539475360218915420115185260276000560858001998540389463337557384082170886452023268923241856372575340116044531176589591610321705097422642906238019210116638543020326741869430933456854572232463670854667818910377955512669267388816998167601880362787981099073949902480304689079942716646879066213285201342812569777376652099443941910143615583362409535224694745270254416427476270928881964392771916504178408823498962648384834861388878740215511078243878897105841213459424397764343746302411554431972528229003082583523446629428465754112027950061973777300848663723646225695729733895983593619141039672795635361883907538177431085508382532304450924390275469183146491246155799551498739904867024982200268676238014095766283034590624032098151881611204523979992571111923573742619615851907881989064825157360996436543484537191056393631385932987806370170085046375791135142629552126998877729801455943052554560711870625410687304834580378127781641719862590461331025786331156103333045668539516628465858568787496455755054771190532162935441623729542996026757167823343325294425461301497103297283630546208187111133132206066248392027175692409750847417083189041181571104308630800732901885164062874761427604780066892125996506465418931301264454343612491244242725530212162439247124353260723488102218583798494780030857077751466985667475099702706571016565943109643044323924379188)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93547390294870793949479441731888302373175064927237,41216362200273177273371357299252232,17127529484558481942491710154948106791248459057946713165167132162438336912979517174259309861084590609070897915052565879228864325589507204,305742967166552379437631430449915370692,2931641506007522030163795942603,38032207385334822057359458538244561179789811584053331650227715415971224700107253154944603984228269793361331854544,7258778907218298679471485066206942448282823565153467997393,309095714189263387098967414301487042294216890588096835252072748389280686349583163605562829189553175672466285220961500,281815159430835933474880638420690148575,22123651519957929005267088145635564805883895013,1372155429568067838413612454817738535247079,4421760377225635721986440137428138109994125913103484649179240802131176,291120890879548459426253355237125070065,27941518255663109880749550994053313780479392819615710884790504317734100213,37322139552742917549580387076152566,2052716168505033313294209350565311702736124,1312278361711400486564420359292894475590912,5909997299839879846613365721810971086833696123495664590090,32291963299983678378700679437032733,980114248202385681905553215717636986641726,119852055196291169413986457765953988949612462972224,111694650966096203702588197152141438696898802048342889495338309,1604468656207568808488523078358324660762511776003726759,612000140148170766287616538402003332787119311179811434894655854350389657210198380100142476394853429929145677035707823,2504635087535698116875325618500884289166769,1312283015550938009848067245114679184006599,199398154735254251145392007460687060424,22660170658451961857401486635655046744116338127,2532112090638445667114741057957781851324164652792449495894773388143074013729182450037781330804774538226534015254673858017,34400789148326948359630810229415394,16226957768730665866535124361911781,6686764528053851854386779404447907049485563766154091515448022566116841,175756991248212582394792564435435653304616612404714,74707048357931001744081587537706937139374243057945424816233475394325522691385298881031570587185411922843301682669,3723874771756197649870732565998,41070634173185584189181341699612679051760609295506593340950048630109465886365802712671406205773725771221964547804521398640116,282480503645017114393978177490280521207,266529767695598123919132492766916386298,201698645310836109923074713529610472865379345112572,110288580177369587211488980321342921419691874428782945764449789,24989127060425174139433011466870271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 522676411148967229856925133643630178823319893035568986757527017078329113544421791661733047222737964278466791223399538391314869103343316978804175010436883253177198722450103301089253906900051310191339660848506274369203640874145983152135399955660114833629832897259320461624928389095222625548799013256435592163653396925380536550085157698247039608439016732058876738778090638611142275151659871884818543667176047929999978502925602491690928987000295239850306678858175149393206719504868769693252550602568021921300822517995552911019060446713917806704579187004254750362620313620613590933222542387484168941575917469412663717995234532495961136041074524796313973891081732437177305848381457585550964017496480862152012750777348711487135090105496202671025659030211391796619042360088131747557338310029215614788241252704300137937457154989344892886765782497109861213623001847536591354763701325032872567863352845530861607208496536759383752152515068518308411052978753692030342640632077492169301449429280654132670797794742363451292742943132880465889602835630746608391212416031813889431701122699820129018056294193442087033273837715830854963521553854171087309563963219735405682365020996772235494295981050797407121336100479973416521419679360548917179902586279873544987604650419574982936110325624550761139909547432158025630966647076789838809018857729505162053241197703020380540513136972786887276130568705398593649344311906202431277482164246045443966337477183628269021374167691816605755160764034352929326475033783785015735717479430105543777141794755271157828908857805416186363009101127365440355530131962062224999567847860334024303846432558297459123486184158712006945850439264390967144978384997765651608015180683287997006348675960009727029849969043532656269667712864069229697669332199447495409238001350536271239067280414749350843785037306742683999824539275260374475119139165233746104491343467956621102420445970520020872489094976037328953172682521585349173319984617397038754080126372380102073379887236980786010223828937409179710177638261001134894846997732037003276662681134716944857845044793657302460434974948415923610641653078939746219065614201664124378252045092754051116313754336485757036055440117416038764460501078329227210099799135015578588862052043607785198125654347442277989356411187870164985151010432866829413573680271088174281062750727742045575345476080258263545395193767300033284720376737314272659015676239795957291613621625821418511584982457921536460920207168203315498487159424851769960701588862118475874679772951676937352879580234428080879067200281952589165225928056326809752246920510825845033714027703503486082097080596385672635700063505723145800953901930144577851087198485973623033169638056992807082115098955378356503679017821256430749842164532032546724994027594323125027541298617634779697298119562142592610593070336256864008532143697063978457462999657678593415134001796213645806572848977986201540890351504929715982466214378037306151958021100526844544885406900559244868685255547354756481914269453)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [13633846671764555065050944947489259058713172084624448364033,171281835008688571678726498162810936379755678857676074477446881142919397603680978942053613329662970403679396369155162318997396997,307070978079099702552186980240160398855,41657212701525202591721781948902087806762776370697,336450635146736305677773544480711663794188245268285603074797576817500413233012727250222548950294293113379485376846788456490311180,2945645024209693877947006552142781776731665,42269690500955571663360742675095058,38944762012252738250894947814120987,55636695267561569361437,198068683499097222694006407540898897440,3733778287938067680007212080677,32536709032571321818201923099074090,13630809339458529109255876914552441,51428001000310061160661385376418729400843339432468774318775938,319035490404372013900286766138627432076,24989127060425174193493801596788365,5013505148093814917428154682589214784001148947813202786168227221668621360109022683347480647684174362875433471395431030414,581529036347038422503890577,250573108014764669828422560478555905683,4605885061461677955075612452217020892824417676919248694572394260085553081890769413740944878665968755734060692,43830076421878430408342,1312283014171645010603763804699612133465751,154937060017986679973213502258488520698470046375577,329669071140174287171688991064904441498,40242806535665806539512814411194011,162185369907639984124642970757699477150,46773137541680851404235218095199780574912060595871,40891873363220617767747731477667489,40891873363220765539964258143149732,41944884751249412695007446593412846,5568601844505471798621757188261172535809196647184843544241236850864934081037438003604140257765498714789038968102793092848,19807747280398367016791749030336390853886843746321500921217868042686835592588010889827043821450211347514736855758994618875599670831324913,30830530399281401352353120112778999,1350324848062409468033477879998450888613624,429101211117764466814308022012001759670683001930418634048097094180181361963750098945038293277365050671243715292741069338468765323624544946479161313151000321,44542707091877918444152803567607554,343615741612568149783125404800753409796,319034922496897067024669129619146809093,96426091393336794788851540230116442001113617734973190889283340,175391615762647300742878762878430535814357351145229,309096766593216797811141945422435692025647668222017099869594112924351141423143933894277393705155986485501611527479086,1312283014171645010607305939876146458402608,3774710146314682458954755723404838091667032412466104492150777891102529,24989166674506431271601809581186928,1568460177171815787977549467101376294105667460831453041,309095714189263387099000809469283312818723877307375552654805752149874999614903622277135106343994060116028467754147698,309095714189263387098967385774528878696197737293028063013889165880700291071098803069990483597756225734608928962092918,1419776811216977807272629834631851447401227700152305905216242035429762506610247804012917393145642260539019402302556162881360616333200,95279608934313838159277126494651408851852143062372445471028931696047837507951469530887229667712115196617956990921495854162746822210411929519,420719284917761796991140472910383255156559077633543484478990739854149564487580143246478509772964177658542470840227122992244541750645829224816615345579204550,138129464091575784801959380121274062638091226238267239627166135603360006511136324416647451111299811662308544035478758116072468564314702446199845699775880809037761418050038934266508383017345023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4581646681713192023966179315105723589815360894762176944839695320278137832198917925320003645754118412463030596859710342966012101289736431303878729237859474131642069949217738277073386497412530346081933300895557151471104445925141961469669769714319651070950886705721866386000603886308996300360915159993832429824658600936736123577076687074340886768064027454722970505802221962960740515165806380111934760337181900431168697854278846227760694151898463301913714866958602124396567771629075318521718360103676899293589120035070311420965875767149428573412170178029715109616755130890601212736286407976433897045091073293243442236417818521418961610118803457080718161247613157550073250308857189583386927767488361082834283134318239106187132115603966651223328130295018235739274042674944602665647157880872884225944651692926234280008969803665191841997004478976003266535820054033421563485716013053148541149207550820202469826700994331173089802245943153518505840543781167598119572366506052909168305597483606339935262267819172195512193631589282637175089576690135580413597444605113510418045671842709710719332971402787586212413402239388160195865457905864608096174886804583592755935349863912566516918017618374485366980369458494664589076980722607667787620805440843071372296786363217719424710973859445171707907009070989977471789462873053573287396523009297315181482200315492117628130327249079816383918772606726475557712762195320663199483477652988583388375488828637561761125387438188034048479774597783425141290778485508680238206430464710174508570609031101403636945686255663104708777393559871339685507460128228162655329843558412225534339898719463182267783493099550137644389420664153335012097189262099457940818647504542622101234027032605058548067517205739998320477818406586568508483521087071245246582961935679206342594953333166834695924898549051744800862908621480497261410256808755511624692608634227666612767879285816078332911593118370079109402995715094435788610883307072880248722632306581512319195680301578594383963550786817302488057201954829383988584944081658480913795415596819717234053826499444076665815557640493935107267606726112677405280946070979141134780430783773980842195010648014265037573779212232616347542884210423993216110038901971435324604044465169385168710601428862520435670001905200615567627266070735833019239081375074541650242103035467576224740966817576086912121084566124365201223704230508864820213295120899795676457574529836463695356873619262386559345569002938408693371474602582216928908029264639592212872204452791670117035218111436664059873473009825768848853429922636497236790814432581361756951228211216366127071373264075612285141632285753291537871485762140705317010549885721429234869434949218969101732804675262963598101073780677285520217803788550353751475752032278257946550520298285138275469133782597381528263944131467860791708649532401024520531105050840580323862860459401165247870925522031702274956712326798591596710921294881816684180069124649978680261904128790930367955272607039860826844076468189815702968984727768553085631936993137190957231756696342)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37731410423494065807979417208804794762719450353142965289862334665295462095510165817887798610119303515605360025689,24989077542823602850340397254484058,24989077542823602724222016844243035,40891873363220617479585527731232911,329669314529125799799556395602015690899,43833805914762177355931,170161711725250024441809581325106815134,37731410423494065807979417208804794750054359201147073799744902133020772528758520897304120049586692539162678108337,209003788051641425025703764106371691581550237823576638971256610997,196739374185507006538154966090040582327,5350289552529531064,56689829008367183258315882570227824510665768040741333534770540492534165321815656370196985193037695003660995448902852099605551643050489565603843421380880431889621177,1312283015550848863655619961050123774206139,319034922655365482344411619221690130620,5904945816341846342780395508708141074579506973088866294626435203342527,36749391380575556346049,3114405128404546532645866776604649949871473470510310891715,6810308380060682601727371244143009439618893955673535323023289921636500404578456735638322635327115722420688490959015548469347937464476004533131568107513102573764,6810683799705880349702080871154298162799918831080703243282955963496973779334389054702749037133854520070672853279814005619535729778606686498618574282758136373460,319698887526994758835284775178130170071,57868016081638402383663061886330726893618753889877639979670454171697684704,24988770509514605687869306175791329,334986226591498465050957731244659187968,38782482925964454494566916328759556,2091558475611970316808828323182875710648296027002341817084120483784470705119564147785648332424207454101859072928424550096765497954283562601164274143222943639710667363271759856188629317,309095714281007814782570702099149225940896479087649622471348757413757358283395959136549594724743950573658714776117581,460771810079835620928045047086982984325846407630477962167225262414,1512190372870209644815632026317418883912235922214698007012689311730424234505982270276554801945404811235112562827092105441780227057485621510644069,139262224043036841601269009391592070347240571110844599020160242885438202927736037497381223,41070684622532124165960007618519012583877464259785354132439518041009271232610322546998013436866238139497893220210473496060298,37731410423494065807979417208804794750054359120255714462824599535347574169595725643070526692375081748346028794264,9345729653641689550009103957805693820626585562647486966611607327066792345861178946698554919461276,610768827583005201325214176965485588648172681715057536660402987106041746418307948273009933490345457149609637578908136,309095714189263388192826420645406860325186859059906743591307433410320013750725184298070717980754533067814819948765677,39667211732317527748044549214752904490276721058559375416671299712971987283309247503307708325032161614380845113074129991475711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 131760049821978949634925342265911785031457997095229186386215554864934604413410624875825767130325555945504274834243148287632495634511858102418633992172822897272534396321824549792396898484641450287166484316086701383530376991280757064359846922198330887263245342440203044492923440280768493065887389180310188488462299143799999607906714041562249662485777732020436754772729398098249803939550581605338829485157474286639010329026494189752523452009007126921138941295472347048759744387907805910427092674191967908260697707433396112796886765360072563098388595993158011688053927870472830929437588061094919846743084328040135851278510406411074363242764391017449536894858333875486032300544386680871119319349830446928216381751592714610180513044598832209630822050379101067334192067940569592432301434645324588432027555406038340429713557514769077395639434487123089971163016427633372977331685283287439879051455297675342603292648456733020693580959772796961716761150063138670636732245051759926113211632799526257728583658326457106061106930837912717023135847351089775287116563339583983595328254531409274693722201588084746273982783697218096051426203500899951474301212939439840031578812162565267321809473971058514896367170741329151798564599238095421556140942500806641172069288558160962661390051643610730252039139885570169916197544121400768420436501838517275003590817293301284909171144070061679016056641571023912142081009625654556038277560389795230983377138959361560906624001406890410378402252482525958033752531602367506973695987159896201797164489622578153008752688994804177548537311319015481900979409376988387132359369430442308079133434080891896464858736061884583245948479610150502196866207419887349490112545856584750374639195917229852638265187809705927000914888792105349893486219696525398422747462012292738534845448079499078515508385335336142504272627490911870920208408983815153445715666486090796195512345288754814580544135615992994525831411124067017190082189414402388276338796949157237892925400662412293317609402408383197804735401251008484190882878388667593842362204558876808950075700675689610040676183344549034360717642691535562974636550674160766724997552637271695985082253919947261937244102925675718817965162967177035138668258317695130536450537877319579010857268431017395498785476793310841769911856241195726246171237498488961314444578559904881882683624146932748641216433580735827468436401248886689194187044876145169615813494726968736471392902744835863682738000404281362637619237193077578193508627685551686212697600711501357687966755680369770268342373700324735336654227919475589058491246139196829857972230819127623112405086429147212987984861154115117633619301701185772419017100302261012300179410595332335571285877643660220928856154983082643201843348758044299575403620634045528528936122666769165123772112528631239882554419033186708059111666417527510921139518809652236798753044862761585432763984062788783083165016573192100821241408792848784467453317)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1785934792839017555520776745096984576401926,68704644766826881065962341090069484306446368795966006848889364,40988032450142041678898435429302661982234030441197068253987174856302596106071072136708071558229209809883572461778002996470328,24097285393923027820078828769551119,8029183033558495874372823995046253239363445520,329669314608361218967845494937888498450,40988032450142041678898436523161696853112012173938617400759105568150910140783787026509711946582023278059815789353131204256531,111396277626368054187890298520398256430708227087407290864745748111244559002662322019678991623483768495980576646596890922779215292787194539989922363875723443326059305008022626709248539053106046,2750813279788687244875978895901235827948613268560698777134897578322353079764020341855226237208558304956337195722249471638258384479205,243151508912123315398569107712556302799700769992609740165633286339202295927612139171664923030933073782794188226853787894044651647619437638904525008122846000468760491204499933864956,2384866330069208303232065772005795673383935]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11924376775346193551386924979226850107613864436545238336597208396960322742905547090424608858247811488720002062914027501650444804786611755663541582255599455817542665499079201514289227871976079712467728945427950510336205918849893123792723664047774473696418117777949017921780794838980801032683149624372426989085994702879099328574776886343834718566035932183928340466792310214283884448425967603235930505358915998292435689709582409913030146153404346826135278030916343732622143638407187919528830613219286688613663959905201426168143883930938726780335905655090428094262765741543811251618687167061077477467550600381921529260632170188249425541070978825838456781525186429929717519249456569677967390760161059883422016330843399266915900415480981721755593730582967251987457196480932965367921880241658020002975152641587178693724037073209129091147583855528373499885250773919661782687180589947406465411903299189319603664718874304914033315266896639257718232734366907767694654552464114618963044077779236514765598598748707162236568646775416010414015130479054886711767699481518126882096002780520497282054202964513653075574113188037047260088880098648674174438565957780841491813366344449964546874400494331382383997639625175526924296744915363923375046127501587043741025940833504739832619266579610931403748404949283685183504649832260488192704713473579929941903191636672835221976767228935107689017115382225609439511482647898085794595075479603237785993369418803211338923272891697454515510395765842217440972759025436307320548888018081988437304518867245327228544380512392004606504743356301436900557148437747655905393735970460990131833187388001195662392659526495574108569672358263712873912077269377974193173319192362176969723910292837917026741203107409113190835232051061969623628140466484942277979432568223591604113061784437210582729799012830195119282599260939554197560799170762121733831738138298851306039729962068057396368776286364191218305659813639154929225420665437657947362994089207105518311467334678530256905823224301553743010287612607004639641613299802176690581230366492302926755961963273045933103641691454186232844973471996662733836014346938705933810396598129029030408673074946858370826406580216378319397527565753179723213804829383010553048677737899417798728183632814762348168132155567495689174363652228410622861216061511505793062825988349656834890519379039717195060367354504253498335955457262160581586173667348124201666458247120327704323187522722833150472373475896800564272008213039767166583813878139132571388901394812646774775095381953991790582633229829259555562674015741648629967309976890474753117936942330446036854700749393079093801304758035275409842729470593332336963066753914279379949660544690391914101364521484936027823937980073785249173874050447609199957532072720352121012492276540848955988620)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1430401403391332734613875781813301116377740360669939401880054002702305082451534930,59180181741680965493886,41216362206317068501681554790720640,40891873363220027454017541120992385,4605885061461677955075612452246679046637495009796840144387768497699607891752176641072599657067304415203009678,3990348574405391206678052089638221838104980949827318246249769916802191,304684876171174607630836881,4605885061461677955075612452217033557915650564170075732280583252166330464662507055727778840774153468551210130,329668097554835395487708124712564958356,346273872738874069443287505492959896729,373555047669622945851860222816623304046009183432728557936474956963,460797121879776927929628194347018698325731819419200956616713282725,27747594233586262974179426305778855,186104251986539798367041493800747017384,3774647617141430687345939387986394222855407720972780485351386839622826,4741423214996920928220621966322711134756303714050404785107588597016995895921234713064740419291378292687282058021375681707,3050387025087106032244505224364,40242687682544654317584150162842801,30587131580516086306458065924105436,5566462334643315937,5062059176377820386,1663917155695621229155599885541,1663917155695477085372973950182,2674044785055262421133115368679,4317508110640904698101484118683006173193087217976687829808993945400844774876672896012879209694198675421653130355283174633,3723874771755855343313703183594,38944692687610242995666165464835307,3723874771756449844852794631405,30587537599458577859914863338431726,35369026442370291286847357900251186574279458214524970407914618145733521155558622068229124304310161016059879937152902416671983,24792130941724960906363938792053162629396116999319600118972853140580322411164846422603931701609126884615643904359906389632240,35369026442370291286847357900251186568311215082717934147999731605272197950702289343382682759766525604490605225347043356157169,35369026442368938489594583720577564462246715538860006944208569395577252483160874576204064161981957450606486784329157963785458,35369026442370291286847357900251186574279458214516828445194535024792835685038915219888851756818304633187057493089561620882675,24792130941724960906363938792053162629396116999319600118972853140580322411164846422603931701609126884616529510229221363000564,34401432907374064076706435741000949,27586176747521873191834133874255094,74707048357931001744093815722900797459365150290492806213220202388671359392693942593855602508220316918857947260152,40891873363220617767767522686969081,265863855385792034080811748784039535867,20743062250204385837910553270551610234858563338030592319403857255467463129977428926244715401189653291716162688585792917447934,250575704163212074376734539846481192191,18913215334226889645167659275012530608606029057,3836087548218650282398639882063341286376711426,1708167628715096564380048070818724060825105251421961436469190047271519549465570248595006346835145872034983634085141728465205025940740,1436860731144786825977555520103561075094091675292148998,488753624632125274453540848191548721848411002039879889394344240391,1392043343079249322675265388267292750116667592083778547260115014414991497917479188337689500154185983958141988241270186781776451577096,639558359078122089521194250,35537218124944732637031736356316427,4991680133381307973466909811980,32454083908189515948727101232260365,5013505148093943382468425400267714714867798395682115996817609020841257897058436525452621451887172928468181408334164894991,9809162813379557760933311276957528911435703848851173025040,765283921450818460792910241835232027435712170081827823167084235756712129945581767186347454143405061634543943695749169873126340114029804037186833,37731410423494065807979417208379709945372130170939473803070555653140116164772493335488914352521561480732744983850,1143486925016386060875336591156057220758304317168002347,562828449929845809692363623453035427506319085088816787773821527344,539064432335400270943280313782949294220594,40080557159942745637151869047776563,24097998596086336277165312290071863,164841635002737499569270153615790613819,337644439194155470975735259466219038012,329669314529093158359488726065778828605,30992789678528761538912330890847551,2783189040365074744137563284802,3138913077494542675622475559250498313835158009624999863621,196739374135937421156496326039563248967,196739374175572055333279691436420506953,329669314529125799799592387015102440778,13634565030145194585845972088277159835375220777737631835467,35374939041075038335547145779291468,329669314647975301553143210652663817550,1372160747535389917063797594002957669541199,81921771172212217620435381021633785146321368751824622708951475831137967284602377167967550840142299169785286600017,329668097535019888836485723184371869010,30993730512961275047298244552402259,460610477334201814514509142,186104251986515618079329415776251848023,1619481206735886925697465799583976506983322694540404056,329669314529125803341727607507075474778,281815159004974888111431009471082800475,2931723717094461788736094217565,196745947043162869976695201307478467935,329668746621658108987289276138883917152,631609272031139247575112625537531854890340,346284257699108444012651162648282473830,24502408681282565147809609071142247,4642603440592696448235051933064610369867305474807257744191734657544575802806077132111000147575730497042621800,3050435385071585848581788837226,2613518133952983162002581399864138050610539,40891843652658051479079243971470700,35568799742263810336110,25513206811895526584827490859283180378419394505133579835876720,249910522465864539920636754004606494065,291379607488893421475079538,8386653753641288936193584977902647262204454870484200301943,30506001942105611731507565879403896,5003424392574366982985378393527163306710133655615291868490145002968926472740450751954145358742448216745064603426352113018,2177945404639055260996973433078799273567622,329669314529122172579159477174830376333,562241828791708734750441025064876176164258411523537624028550840829269420211654537005301898733166704829906,5003424392574366982985378393527163306710133636617820755437164738704680041085750013845671334698243036875119793280785688019,2177977970968340910306457080291826774582740,35274192194281542886869,4842137205460200720440544720298356683838432782283396722716386157156318207126922309938594636414386724339250795758089250303]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 276426933350477439000091626086100536590815554112223403442330707788449237250666343525783082458552380723975204860818491397974027260959433651371390188743530349063894372208453257136718851485476566169948465724806134629915947882159428797070810784749207715108139884708904399083990096686802554111824314988787124073804100549581626603726004411892585115559055044791899314042039793580621900821972064570891798316438327482851103639145630970588157776858772104433765739214562738712737817515596036019613360806708918516828994051924914452854295835804818229545428542107867863624682791297293695140807465481863079566665121188094289660889443244927550001188633348112693503754424151614693978580205964416821765520456742255952683913658169857105769828973296447359356689441165998598912384905412584905196075057653288329636418402499703299550089522897129478205742224089741650516397557191940632978580292047600276030573002470955352795963309820647540723492338684568406276868349227129631237246128110829391002197698882405022631601920593445018407442131787166887735713936869174899545815600461160458436868151674396285132755342140289761294394436917632225177624377254466345261318930124443194954147982746787751661389745898731230810710928295033503512704393672475500861309251655590062172760349658256765416038598262896225308538575131943116390936602804880123773565594588262608675843169954350834535131104099743732186410718339517135894936833933539974640384672501244353504089196136128675745988592695401124113453355842707280992648574976000473903258418703788222714909429496708092355316696529674704949109707985670276514462495687493917548103274108008005732273709998762071702440951433428513855658289579704925859014432617976454815360159434295191492823848974488730603484568436514503230103005060961101230576128248550751247941773124113831112296862666687435491450208648939548997564155550495100995723549274750729110106071260224173748242900980369212296091845220183255670496303127219438111416932606691979007634344829483966544510443774567214559529888429910657481036934010499493233798430212979157194438376218600746686716932288216045225528452112803082673898035196144842626401886717068650882811558043369853502334710094226015472667071601832494248300608133031190523825103118661109787300939061697031541621789284332339158248851528196203157916759377183108841428782908368881056727295917128737204089254041783752603044767396287701504927322892134854920602371962823743094707724865194090771656071384813318730013486583813432157349003455817305717865153074180039525320905224191809520541035121183474733135468137360543214064785364023513927112516521993017592375034378798350858936848890119874929880444535599772419803193266021434651292311910770602581166777123996636341372711002282976540728376101550655441501443996245933635888308772431901207997509498823359885605034559834761301077104311654394846045986792859961853256956237110259839899422174314707393686144617985063754546788675297443403184425304830437947657901644407962729928440011252395739348650437233103314052176306724815102726663109148474581943473504599905718455873590114504878363471479405770672833801446321883043149905255965969227957281545797346033883950217267042343261702137245139496978590992322114361558672614574195284477350147266217110983682799419334713867513411182162631095896720843419391530993178054342347304400270285548475335555273101240377338622981594594146698775697731493322809140714144)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [562241828791708734750440973155644089976090156965274667812297957818586338296109135221643641450710037538324,32454242386275208690027061110646295,186104251986525291257152081652191766042,4035074530224983934724472673640472624314910102610868441100048943569733090295150564469822378853094626626137758183966484011,9119512739005249236338084902069060198577991249274076703598282618536280803755837740811084227976650384314836529,200722433813182684585020317336536032828,303082807343625027203054713208815494717,4922330094145600742679947519557,250568888887314100217177095654399387273,7692921405898448925113351922945593849495173502450060266474007195905453099571364053269157826678286545442254436361912790602169033800541650117999044426,4317508110640739561718088833078312493132584978157919056355596811011190676117595646618787892069845802303898020755330410322,37731410423494065807979417208804668765546618873596094080403115334778807673324068880108894682955467880123684988755,1287202962679106736687343027381430348498241142351472554,2177967337063076631512812200124205299673003,9119512739005316038899374320694253320697118487090051022648465523627849224913413292870150780745672918260885420,329669314529091949433669115851025426349,329669314529129426429441286899326527407,319035490562834385329197367881184061361,9119512739005316038899374320694253320697024115757380527052911472729095083971259415989666080962224096320530354,23690844888787910139488164185745331,2931723717389609693915447044020,45617703880302648059828929623332164155439791538186291117809012140046186552500878496087214609098383517914142663779059088074680,329669314529122172874451541530777233337,196739374185475576975818381134271784892,2177945402286018432688543975636191039465405,17886569787365322013322498327021808846188423107,303084186705946492017031811689645090756,59181496882960028673989,21410109347354536209678390002103266839872153543,36672904358092898409111821266036681,17886591607977943281612515456682071651689277390,369546153927247477845391475772064573392,3027418467112922487467875854108620968372177,218009618266481635195353274313408161747,32535451223836782358230768685426647,4317508110640904698101484118683006173618008984682510190289957362679886242241724063209518409080401069976587113301463377880,55639722020807794763737,493794422355960376060090964583262865754393388836362273323046625273880595472686811634453244135840145539539875215288287,32535490886282156347190367781136353,2052716168505033310875619715401946123839460,2880416480058935785818559019464121643018219,366885183035735080069218022490735257581,39593719908333662588642293865261038,319034273459795795980652983019463780336,1666098242473152462940372425421932816607217,366887698529894910471126192287478491123,284475319233955034679205867219640952820,266530741340390783208758155686287026167,24578763209933412143696638596175084991903309109253128195427837625305732688063410546075250479424008527692971124796724498889852429971597305,60277602729368570759079916018319358597830839848168957476387265314375513934248087351615804821641048605995294631932,32535451272199866395522819577620478,227307561477880284767303262221493807103]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 145439603390940992703385212865533447480512814959719151726155873188046091535453122096996848009137278059213432082394212241343890451684605232523419420043387162826764418239366307603050664370878458409605039918955660866499626490878242605249206171763770606686073194887616468129950581871269945765945290837525796444014615440096016655736393382047793943025542556815780914768669048432971155676736175568615388266690039950882460077749368667993282744729159735658508448401499983367038564426459069375139531749868231255146585212317114438988166431207931628347789019798878705130209650404214248396865274448993086147219154145901457985829308055774967716261243660956496187151700711136080520142533483950394624411043914987667979356037064306211311455131082647086206059984632972359612216231699906921577733993609792123400420371309323625483272887736114909093234222507365045163781784611309681359056955393056750519718647400178126592238911180484414321313048376173683592531099260763458981486345744802031043829446367279183541538014214122155475918091841603195025394828891708395745100928666127136098037964473754980546708909923795327376912883608953418927486037559806296129659723329630685159514104958844445493076880175286865015620131254119620123687249690600243794355505076551421705246491286043474921245185790718528574030985728859901110699308630282679752014288757849783886725879064256606548681346684984271054426069827802916147173845105394610737629679077059452087642985659814378488501686706872472520499611339508673943880062941818684265244630184870076342117670800176541414880305547986521780331912904776097482415517933873916756472593496203998565014977889488118942874168666617362862984845339964124160718498394799579000722512265284733444182961466547341098286308088939476564605676378461188396870717544919281900676020791324896153640556722900648925829582867379763545684206071621123613325358702781983427861794296465418692490739561104448476246313580083872444521100097600461769604694791052184946441652519917615251735644995465874586419929569913575544032619068359685185828684563188399788335504892651133278462998788647848218719004040218710933880521764692369269817390367098699169326447715192349069705078878192866051048452411442130400452359007423169281822681222822134165804215817645270501358299698921024607449657463554456825748816562524866255354564872685815700079491024344339855650500811970954635460089315436047059040354311488708878022765935886286944501131318697419853000225683176922029790446932287298410408905476270732661363848031729113757115285483073847170200304044149840688406876004007133261338033382791399245077432151269111233014494748940467865871645891010334876352874361426182056526420779767831538821934908552572735142014568895557856005728131323924310934009464246510783654201921617306488666957807429228079611354893701743069724382266105741937419561313478478771941419584250350609355152084748281795198981238074359051842691558015968968840871074723278191983789732158053526794248615624170789559553028526044995238052012309122874082268)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [27747505063217808199105100156446720,3971615120354340071497352980489,329669314529122172579303636350887536650,2183456387804356850288444191856325890975758,32535490886282156347190367781136400,319035490404374431752142273748581492754,1304903504746761197043282038996296165906674270692018917102199963799824099638962076553348372724080933083478240983429594157919327383018389656152087,857388427332496709027439675034057502127504060763594483870057998368,319035490404367177754430598042698655777,1524593286639974212273813696956225598695458,7358105801924874315420974454477057428046229337592836800567814389887124034919881408213309979188073857040885797,75733821493462521331433055826433030380344491001395567485102118,329669314529118546244638725419421935656,639580938469406029471918125,25714123107284477103893032665637072096400211885629309822216243,493794121558991811694679700672132190264965758777685966781995542103614637949918705699041837017424245128190465560127606,350948725130120261520130440257753360680,3971604241645385117933263694150,666177898668213175204400077851602978737884527937570269630563210780268980014726671927762497697501035977342220102641992,24502408677655787670946924722366815,493794121558991811694679700672132190264965758777685970073808297428608881849956012230148494880606276560810722174544229,2155383504515762140006978224748076798211770362417872508299799456545679728455537132230011890051,196881033284307070272215462392355532492514616048344056231724670875587911570485283376646325341397030186224462411462117517513291283433831639495,696978714186151233518144498264761193769466,358124512032350206907324846569675908018634016854089747895396622232914762581556806070133958736526906274208633631959317393977747967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2585252804948602423761066988880232996731525018829682547753548211090520499249471391893349997940228076418325588527966534315867585488262464411351504980039158115375214320288195917691517042533456496809037346303534362890804064817875260289634886448249066701464995042776144558583393429949617077715937727616033110659030781714791255919632210574690244904315124640161352446044723808731456996727725965991560765170401856367933796663779736756684300007913143221168886720541534237799446065158268345756455736458072897068044886880362592799261549227916436100943630175211098105969476230587708070045155611871099399168078205754698652560322684792995195876464921556294343142521726448522254400433190113886221514404260213056151814539209259082363137157180025934468655438302649281453443171781317038912344504141123811058872886585981671589910687902376194661946054418937522114156974578103289275572655487650072647489438885572807640502559905326797972587097460610062888909028703618505695344729834479988868704852735925295325503674461582503747388296076077597954898031695381352252804055484249917609795136809048821336777348040678522789463193472681495512168259905934637743535395013118625311182202391597939326782193564602695567526350991740592762342957977310352435132838151259189627760813787512836600537322297937426848475706910234625613117476559091174755096982634785454965986170511925937102806765337432683608263521462755090175120361394805191663743003208521437986506226176734753720707397117538758645892758787875441711355025901021206646963833450338198547592710607538040737494542444532609709809949313007480139283970942908440475006002868854521653308979860184912723682235069535789866127119443969927165745255028883067616596879969190565407609278309134290433617328533815024324983950131148827109836630953314390269245353147085447580143085910092534183625801491468964091301383923371188162945152407485493789658756405732633061252662000126772103308870314216234162536761094099877733466514116653564520282194330656964206606911646343542068389303506292664502408015297786611308217685469209658643607839458142431801482483067157173238637663705405388137771963640195433724645174754077455010738037744339128828931084881963050764154111055854873600459538463023977681829042953325190260814479016518126918956811704819000936425300851199722995170457126122950428249083883351837547480865096374984953110220687521906091918017010604677048004191609632806901143990510714772481867342449306958820749999111484671439602732985647513022622882481080235677295981704870037643727091709449955197071857234799075810761920860116125222996318827600699765541709708506030742112177247001351806726311717416933558901814846225498963565117815169728082208518245844721110804719458922893137072325365964384256648459576064189221529353514211368626168182157062282787112969037266806738982854173769954793874701689461154605973339473993302349867730081654712849193)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [651424692536875603595626392361147569351731393642857706973512168154133090794977021961096883571970876847701708196915908,186104251986539798366771284420174457633,493794121558991811694679700672132190264965758777685966781995542085654609213514065140076920050607395865700775028173663,493794121558991811694679700672133707997282556794897180908509645615602174693187565225097754728719163472878372116343652,1617154738846232077641467146105391782407015,493794121705807080091681348761070802171116238955781360604267706564022073072156313256966810112926423655164078675045303,18032470901716439099873196094897852458493131478270619178013685995420297119191395314623,23987901772410653880212697617232235677651396437825290082771067200912231996363708527269596383443653879588668254595296065839257462570593279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10924456892069459341038946107775699907619131968755080943019332112681842069820217976477722103097816813365877806689090064341875073595848240526881356060747629992688920634713390095464203780401727539933024204477377838938272775476803202480006442997597629136188641520838779349118419776880677094551859394829524890612459194980797713700303636355762035316728361821299845501548379266061993203363179496866462388167220522171510329731971994232504601969607827528804658258186888878544078723669007730520893286430588541996859725607772598978281213404383369063546228677263753481229593214784235085433716951457923666315397988415932117939880036027586139062406162330434397689666880076857566056972318087327270328827904797736986155578751143807706472850131042153992843765949001448879809324301286514625849424260339250234160004576068930735518873898637260982833263129038707613918465482551439284420648615590951295450160847993843335144376112962974050308485797510620353764342128318906426758714212134325273142432572149507695018291657584293966213109391774169224656964775047733984227357457815149858889037236089118458981763555990096123860299078257023702892435351492838272541776488110095039576392637391197438000997676081535555587928595136482472782009300086108940721224915224075204114577955158654334191429433368689985314755120854215572494586806074091152162257073641335153634638388088322495970282331596461588543881069042898989525880514932643764817026879748763253652863229770112040061847029837343423323515460112569386573595100398289142612132891013656534204424238733949118390673235378910987820906782713931130089957301188358236690645360050659082829653840418830457282898267667819962628975889273349832999337445075438928355900393050452897270759507954705360430601057154973502018345067902379138084684905437126882292734911020961013456634329020848804565519656837214903268172910379584634693536762291779603743758206214463523174706124855714684653972920756481873849732129683685101257535583384565887491128889459349015542521048249699520519389120727128425835337558706121430749339780436629776994189016520879959121636645498998851865849133123962119818185746388527144196638408950947808145708452409190616178599440890679600472718996690674522667102468913789793979575448884918193762899770413781798942457444002386162023264925924087443900332164122864758637480080840801007202547650501897233420891532650608499683345836473936777504163410276027851135058845785331490351691836647703276166221744684591329185622209460572537620092250413785876999633333252948795708422209532065285087502093679497192646993175160776347500122391802783648349675739134069224844160173623029022237960719796032457254706907486786954262932288204967130951806579074775464417477034042907956473619750453754696724585362408147670430)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [56249648666964955283190663213834551974919658980390338484612171,3228691499240032483407235755086,40891843652660117514415499441253456,334985658654321418679417788517815725145,329668746621658106478532082114384899163,60277602729368570592205927841623255102027078381085546780513082237497128909146145753006100871028270802642973863004,80553850988532801654050753999614143878569692121315323819437162,4991675296496933422904813268078,4317508110640739561718088833078315974213181336976855058927421238180709231859856750082219292943739960689293302729455807599,32535372024693801129562806491294864,7358105801924874315420974454477070093137367853510993342680449331069147276749465173319659241512809747917679774,59180632174237241257119,7358105801924941117982263873102250550165262204076140624016456933105805653535039203466131091799879465455168680,38944613459447729001544549563116713,10015349881086608112599046799187730522724659679335095759837989746771329218490977467084663658517998676630758000522667674331910518235605972576827976882,343637971400893650224067596327643360439,319034922496897066876842902878543686840,350948725377710687525038535159185255609,59181496953337362787514,33139223424215365358719199045393913559173082822749172051706092127342244026876391981239387037832924621587431183385473295953084,3763488853013401885057635495101,2183419833060481286372230506479087317724351,59180451995067237215435,22717804196364962111123675339271373,43570587293841843621529181773212881,266528469522361587467326329441138814163,186104251986539799547633121115227991253,4045167602178850217106570369776058627592445745982594977659282387510296572746615654562484343110687862876897007124219014369,898206274649040663816194320447052069111970483896062311599024526062572367638947609605244285204153394900220,17887250333489972087934066510078251230606503169,17887250360741661357037806200642757024884567312,124973555652843422789665258431223016889093834026259,2902194550974443747550101626839679954431353,493794121705807080091681348761071288119970989356312489166370636530209894837171394082874705417781592908713396778675703,86754866824978850040666784474118352404032526388409103329883052099407513164905221721980111026356409590632203513735079859182587844347862081889703341174271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 20361415911012783656146566149437081773935846246922579933491606734100947547688370473039970413140868957946389616960226942632007021872831493541289850600257742604188375770639930131686775642509466641932688167390424799602155476939200405173442467208314058848987536298819213160472489784738359062188691757915028691851522127583932452919727123944947756197632994195435910566561731895521803705669084518470322494044910533675541046538095257152317599988458967062359019483540479819593770960832469332062440075937749434311061660563525168337122592425141820777624245585288127377500480775076123819898791830888005053081625255921997328815118583156338005640596381189468988899065041114161417396196758016937005255150980035232773684374681128656056494646197234661376571306470969715698700267383815016038310190491139170014286461254032969518171288706639966017788431182183015709554371985258981338231657287627758510382232101584635826076662763913152258997845413042154276825081789004289382643228250321378728136624929041779245717074843785319467254316189721059676388856000743519053456743067661732693598731759159444695901739800006675953224963936021949208585761677535806929044069836858148414073299291543444194568527213007996824015733985205130513554486856923386607591235517188204837393968541340627108809646631897609423037291523225095110064645121461463115667505192600492168030743759600709617429647235513975835987102797266155160162213796185746611572161894741027893752871023866882135274096403957875141996667184756294502368804997128755491583495189431579726458664397801829234840034948708114214716102806708093458772394458058613879262471989064769357119990935219302142793080715011818376952747241607663614467840678190225600774817709338246109524932602589710469150418635587000166281039327762777243139910673178324962016622896258835306739653885499551323772054386057527326467052420157290909211052585220178209523625035631408461938077022473010672612211758137744562668761564547108615212789106802764121881703270520919986600103246643427507874093702739741047502014313516655992326428936859133220068455266753347639795958854755864688153608273422552161717164082033517193400396736099413256688941599907554406147156951546029179226999429636168223365276254808742712451715794205947910111183830273385375872484333051011026325878605901252837536601859827850950748821247890584326183192644838302512412751953878102865416429507789388680514848812085056917463721971196508283780578581600506908252686931064159306485758940255889780579671440186538152861718828280459397797250445507160885890972601730240288241880415049807812325475211301864878027410542704069684901813612992466147417077658170245161547629722634056614779643456459660289479415446064611089870508611583917372644646064476672690111690104354326636433528117764277138279790009539374099019451871935295091165265503349836550808911544531880761234143204420954672801548586972051547767568566939529144435248779601035650082285820864)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [656349943311424913497161272373665521077366361051665887807005753869521113724857640754628535663726547531945577396940338,38944692687609505233989608139665172,7358105801924941117982263873102273167685195567827068860584536196882763626127700489267196948564469408096956193,59180199789081468284706,32535451252855577127607374356950822,7358105801924941117982263873154159785012283745338065594885110356227426406622120245178647237319494557241552862,4045161443811260921402816107906119337188770805735823348656508319760289405686629464221353529357327315854555377716607168501,448747356356314721410528120222791378060011264059375912264580437968668631969783,135625566473208993633418468151191810605020177525363981109515405259361099604377233582018388733263622143]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 719453164529889130966533854546759828921038726087758644529560371148929662148920404740792595660907177314852669827639946564052234871228598155879321432422429872259924588111318346558683275525227274295054009385855771114095327358475083158391747425867339435783652609750129249793069806691412979633323446191270092397715456872749045841363286297864136781732928224618926857042056001828923372999808145441553353715759615300387290721667258348724076789915845988411802502038470021190747857285826828159491793287291681461428535890558002952860366081131336095591313922377672319536594624041944724685307443683333845970175849858512988188321411123797318455436652535165172738704996735243246466107987686435315470869065127967135492554211654933413519620022032833476440031224302980451077759861984828000662190188686780978091684002030313722967640614826277931906260653501811578941474904027763902556180885506290020568049155566338667781264028962478774505599163740936089029289401193775264794946871409193245931660239873980423831709727348037410382243691975000272775414331309916387186097650411788771077773547213458056137671706609206302384845151730080212995585727032369524876104098558226543910440863925876936649942102918897472759894741766334797223696708521946848362303666969151020348468736850784511703340848521160753711675236345351222839308450936309933765560623506581037063543005977867113577670694328364446797623856498729698305179924009412300420950017163738560678653038700868690476230459906298328499822362465716961026435342360720543545606046845076566266538297570023703950029881612510469182446078929601385467882952424701008936149075646040960784629529221594463465499834068900359966990978439987575585614649071814657635232939429414931231964643633692121766319334800304610238031019210485791780623788309067245069465737844623355403243821051902853866417014907321595094936519036644546675629607135831768725519453250365872725948702551173779636100889380069224268335273086345937434311401868201993343429138225907424198292642505439409736635633766778785999864756939087927681559033609548776288679403330853630714149729649597986070301625301032942585928655550636608467777833704876381528643132177463260774409681086641889609552365890949836052981789568179604763814910471480614576440914670499138723145750341614376173650663487594937084048187169858879444422125677075153229947882898607131987893177271606305898379183837419559699922342209756496436625966829446328072521971624987967115938702923059062423946980827127875690070828267434165602701579693271448412152958048822043435511959478847040719286259134890285116908327342491161688258195740716263721573431288726991444140654988520747161065036141056043076724049565171799092210619712342516878343821105119146766196510558978124362743138317759725833259068358981079957)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [898206274649040663816194320447054829850972158592225570661884328614522894903448039796599498265438816677998,4654922961124831598195175567547,17886591608646533166635421320141224239601037515,898206274649040663816194320454293270991544553243466543654146676476646378775716786489469071070971937534411,5003424392574366982985378393527161814011641963597570647617913085163661366936798037393570065179304939931267076098892083660,41216391921714895220887386479571405,329669314529127007691835871762069336527,60127296004071592311925778890259118937202557382627076546539108019875230382317981010481826431754840894717365957072,1390302519286945106811981047532144914197045884350571869461791614491933925489439871562708702473269923222447946987414314854722662777032508602167771,265862475864992484459050771678291833309,265862476172014913714276656448279163358,319035490404372015523852551770470363615,4605885064195808163615667262130708420678905370922910477841813073144848747932155469862625852978942882730848736,4317508110640904698101484118683006173193087217976687897208860613277444261544210613561955893787059731773084333114308800994,41216362206315444827888706659987940,159294703296939887825216947741265947226986742194234420358397271959054805686532020100299963817698043959969714118747677232834732158568156475879,159289978606782372685947514525915059314774105498387790567785679792803230206405008896367503478443488115023227779574891182277803265476045943273,157129267905164396568279178147147259322769961660906,1436839539058758855902695488711045253046835878170407403,22717804196362452921568692107751917,303082807343626236128838351819945292272,16771684982581668903486276868553053536996569586,56226864900163552522739,295158435142494040066766792794669402155403753592981415152787352906339050768998827289350483838241967940557903646426367410896482805,303082807343626236719224161600209695222,44217594244782757015150464736604663,40242766921589124307960688664916474,1607385814545991814396111838430211977428639498679464445,196745947043162869976695201306941600255]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 108412926324828811987051213346481831630299058860071270942913664060030360063096502235761476665127258217014147191253831115816116423496392785155799910565600180854974405130823128877831820328571364403567226243510446043412151739448951843839630968997619222462886101384204096662695357322838813267516270443704884341851299628349712819165634112742466582969254661200878942793500383467417963254286358273752774779729051220442306975737773395971073876208291282035393069804863464478856247142615477943621457828376012810548266990386262357498433629735444471312303221752815659081074022429495139728581238723851241359589133906248089402391805549294518935123023737890049550632018734134734298971604964497363207699332855741254756068044194181834193584591201869496989945807881758856490434394846157135365178987716355563775595542838766605274795648709174722867569234208378182129217138172154248729839997366512191012308637779502054492573122823256009228169015579959138550437664685992808606106718569306404102370537827216811407196592555859287108967353636800577127882508066896584916204509642227222727637160746852361754934895567193573421946784433737782751904154517838417267272434335802833363289325025881620285464810320573679825418639756044931470943629693835683761142669927348684510002054533279902779073407165160725543320329790794666829744827490215001895169643928362333419607499420502586207233163724789048273735375069269595732415835792065399254929458559539838375701982673350439762420076003401445378575074821625043132677585407916659296628715252888648876520247337192454322889559653799430803669644127503580912808694564394871885352469519612220120709749296342276741275139922056965703641809219953131164251163212974044482089222226604093030358049225619081653102848474196360303575519040238568940923602157837398048420381229766645279660398406323004301572778367461266585662479938553180020274315842078330656911082581004494863239448205348973277976414143125909219468643053102460491492686080066166580899787754935706272113586225724170872237355468057870175598419360100519671705658078920444025280451827071499692929322345540843012577779636696917919355308805499275185673635708611953368063175701919910516478902360294755785723465441495597645081023177833278696210685796500784241494845496693266046179770727986935639765658643760494667231427887022823553953154757908829714668337974615976034266787076861305123179136692986425287342497325707593516931059799804209567219656210125433083809281195576640508427571672430781914234127380031588748311321126696864282623688792439189896745471751218780677752678249543267375159928075699291596545930722156270036683007982913091268731618170064686053038459815592207135384277270541924693253825012320032774510280377087592406509035619788985343121994637582770501209414741494547303587159531255065930131264098759799142401736024752025991299981297851409075816712217932086075395298727081162371239110002349633259394456414713418268598132721339556)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [64335884312402301456303728119705803571010921491505472936677801933210849756191860705358222289652200166306797957634,43242790578232925607100786877379076,36997581385003233618575237218316805,3107078480287501160316876721201896199856508994419419108677304685531674609081028274651871303620828574556840312867978850822,65237724673150260140095437071874711365957868432708574338437558253287079159605013341463510720531982466910225805831,186104251956814730314302955054612886026,1655305898862643779016312449829838001588293648456888846,6863499027326022160,4045161443811352665830499711222441968000080626519475233110461744792101369663988251444736692380664180094828439070593626641,3723877189607530601369071563283,319032975336057514745211180689144197652,2991016684284153768426137399829,5031294213900246060768500822550,40242687687380357523985071750001176,32454083900935960995010528359756316,329668746621649643997866837304199885341,196739374175572056661589379931584082462,329669314529125799799592424398497788447,2177967337063244991358155011841591580570144,4605885061461677955075612452091036385084171017298866273061252735511908278565569276823851676938517986876174881,250575704163212074081496476912137122338,40242836246230291235576752327111203,197406584331815439165163977948061086244,265862476112614344452955567487149683237,196214088689696266405775370902125485525956164694567,157129267905164396811806742675367267000925679006248,1664287923442523240705803540253514760372867783187771945,487103097461595606283941905473415751721799432351679311387786588714,1663911104720699050871014666796,5467015252049790025788008575533,319034273459794587054833357395172799022,3723877189608053049712171594287,679722639095190101234204577686343927912276920444887069458340387232177040443258426659302591462681876393066307373871664,20717121948107259077012255744563227941229304162600195545282694541711462805984025582295237396293178428100534012113304049046738715235430961,674797087523674469993177100441331279159553024949670367402119922172936158401134059123405651560184440840470235397075510,186104251976636278052488242220981465655,319035247015459188965114872111150674488,32454083905771664201411451020653115,101248867497546571555593266489182152887139785462777201987367489,5003424392574366971786107436068282048997801060018865130513562302751116812564923633295299511965267775047228982501056819778,40242836246227191659959081292313156,8337613903277542116253172180376559472889982104378145944137,186107578935593293338102046494376047179,319034273459798213832436400037683016269,225985959905790829465307896514280567374,37731410423494065807979417208804668765546618873596094080403115334778807673324068880108894682955467880123684991567,765283921178237301132385177763047939489864107791491673767423884983185467787341328846888530705021913572488831269158503748138182363417842657899089,1376997623187579777367508482604147636084280316687561326,562241828791708734750440973167404555417439542345070132126858765561724496124673922244872498902215170306685,289791500624486714044874275817917559422,18256199098299147623112452505875072,4199315081582879434025127359107,24016086405475827249955857102025348,32690634271340228791399276704267222063531986684382290502966167622601781898,45516262685145087701931323194094220,35369026442368938489594583720577564462246897708540957336158470258722960901914235765841171959159907782044434509707878529610382,2177945404639055260999187096408658641695376,38782334373159740248821775026074257,9266296650428613813081177439368393762788971408580846695517488304257043867825500768527565415375698428254335635,24461602957329836606887981138036760813194103981948769361765021466511760315072924931102115176142638576276390993215823770923670,40972854390794690867549784100057753,186770164217079033570787635986199327387,35038498467826420161840935359540802031844357419626913343567130061144488640970222734783327196057334252919618235429471127712412,319035490404367177754430670610466091677,96427464940358704184798752240799692157618844577001920717664929,24016680690447423586504589401404066,2482859010624948185253104560920455786279587,2986035517252177320176755510014253028954358396233980634981081722059858652547613071829876826246123770185723010220745142948,33139223424215365358719199045393913559173082822749172051706092127342244041843265230547754273917201097755352238431492464816805,75910346190205898844980282068743036665135598441176197261256820001255556035565831092869631648588997495179282854579,22534107855443944371125913374184156545158401246804912724763337091264943144279283440981100857816968790856452074047765387684055095007359730,188909747078206799008320645015816407200292197741301,194754014082277355267317052295841282250810243429151,95279608889947738281388755668834789338460508696467520615387485438975432174343098855217907124997882306332466884932839127449525927604591375284,44645703316348269366671688041455573424961894316508771459207913087277371091658308170770315297920501445483764495343,2996122432041164985563336445436696623483319332827930343059408855653551130274467741182321367560543200809523270981154616319]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22818231736540697548172842489028550641489088902081178257669853753146320943133433846057426795993806949124605713077430014509737547139852270808123620917045898420910886949543135778777254339589910341184132329301139667227075533337873945992307957434206685147557409376308393142227177493047156648036536368320022288035598854296440816293816736376509131711873014658066153639315469647822231942062287617229477184818445102398774156978466567245471987107061718508886982922930148114519078640194686236246624793141405079637215793645890081152958977964143184486805664130816382721877366963869280980306210886029161549009254629981364480640208239497357213685569716409396698622892749453121803798936735640716312228904022764187482263572110908026022246419982534663992113402802914386124528521310897498118561430096699998486601636588147721937052880968344122814751247186122116743064555444916535088602769353851569639892989275893129939534620639288829771495476823925888776478999583404822212038244274189898633395989471780664449089973996384699205149078188995007335632983107381128537437673023589381890883357324987329473492543739506584936967487561451664407004384008267339946230432080912882908265149520719404101636743846064210384246322795346092737092785586287868395620225100801968306779740601790890519508519714598572884255539928364127504169967905463376985911868350600166215627415880347984179452781920634353545115153561295186657890032581858303257434306332930207125446271318208542480186936306828372829106290365923663446231469851055327977546390046781883493249940373593399596851728830722038431467999127876657338027118548222820867331167295721749284190058253854941464821898115154835407580619544013491935569626025723439131268136534078496933346771094308098567269068683861496028844380396496374832320756110661366716424543264704778595826088556409003288605762450478124279193313771229748755870892587022908988877359992501551445805292007899290318919752234655177853573190145012181828446091448313431628633271007500341813844422997413741783724885434725344075339244757180019724964766105872094426855371406359522931176148360406115774658206676533044565616023767596218931739636371328396264746707652329217605993835150669887888572444874038654392245464935452387015695091849080697338359740547102812980143978630057293842557762817714640051728253575500682993187672362706005365664159603763407949778981289949615537566228566976259751881059397937012496798376216617043759675714195602607301973275901558462387183959186065395186563747928984837342265278065547409974537024866247204004952924323231622890020923903181782941204959616115429896558172454246655251895041283857066293970525612460810183437544294460759333064868146187677857706997384125544316434808750164944293812205991552584303016751417265321043275701161678075359524610757746456950232359957153078285268886101807925764773192023098119904077205945812756829690460104825350871137286388722026875804264964365336830833756539236374901048246741805404141838577642529656222052244768900728374858282881589722389023818331977686148904807651362192081423598127804163966737734485395761628492384673966056253808752256618324347203338794111797578578994824102984270622931856519509081320667782474)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [169927827120605325346092522879805758935645559658815802006620068017216024288506304818703107789085984600042797293541686601809245199,43833805884011015844990,99637564528846697313755513784577820661689376882465585454593160,2613534085094501536439913916546362687632521,1524593286639964308753499630086808519587069,43833805813633681732955,665272821729604443411107183120482763669510107004987110364592047193238220872549896449837362887628924499293,265869696888132241756820192842828232035,831060154455578729872437929010321707204999586848591145318830585198,19263444499516045225292899597059955439271555063469965725988070438574180250803445988706605890076230421284348680406265621430333337300481394,1219526445914616099536537751095525397377493637738690908812344601893295638419573628778859598468973396269149404971800719839529300882985934896870775,364891909147624824809251189903245718904,96425650034615178558724779578675883878055367795878155068618109,44645703298426483673698697633050112028219865975197793012150905346987709907861901967505165228639403465444086101441,1647135725473687437713023817811045424173804980263375818664148866060613375285294271565399879747355627144958544692508568992655603774922,365737601420709754254772820350149014994879377363407216006104913308649902414302306597166400445212412117197423856694752,44645703298426483673698697633050112028219865975197793012150905346987709907861901967505165228639403465444891407859,13012353480158397408770145698492256633980998859112571935850055825425306383078338268944725116014720991322971275239531923906866151303765690539357353471]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 81569329480241890308008810666056062904874044925755415326628814719889479502360198401359339918354402591553567375144136898922296658088979940602717935630087529195166684106126133436860009664427722460842772525874004211207730539441033815512792249280138621063451259663446683246400603648785330993533845062239745421444452102820232817113887310223074351573313713331225443654490479744806854844926338855682367959529412152386563816759640538952313031703382884690881993439434504100225573110574236474403230230219869662127731854373522520105290736254891306550341626612501713507877776437874528861004520795951702979741913982482327767016978799762005565266638486559981440278533209647234402207178372556584865448711651401135039702738327052979892940594095045232870907687805478890716642797905527368184538954164831536689825090031780617786018243326891027156778661206702798024871100113842373785177909506850597628538345944598167189980088695649882826609207365151640782472349547909873245379173691151120121998724114458530306351994997982856896184843169371832384945417886394227229387175544416645384497211845555243512502467356960898046328846824462734647892401713230938638816822523841846831412475813664373280784957865661422775527612658033809393485015140448478488469150549620677887353277629219423798969606601068517191106821030343163560595697363394898692062274842185947667229444815428954885619555600006951519321744884856322824023877309671723597844463069225290144241683228810556760493455504333630188165651078282676789898698321112904060716911577426266294250245396991345306382337671487607173674433193787690234649919030370784410712478346934080654645915057747083381530877257840545156440896001782910162313607672072730311014634700629859002011287461810222806136211011985457400717460661874383279069231157262356813906857400678555205700343991286033069404150117190794401081003805099417544287980386037842915607720898543233664990940693875807948314763931841382660252771803880810107768926128155949656137754723870121663999186179021563905899033865846357585468518167511515616357917918917455522880904856169097364290933024535323310332417314736952603803938567524158930715281682871439391353022065553662921805693513576134649556624550053727296005571856934933244421517336981133864155784147135399862365103403167614653990689250717855121083944595050017720389131256342381355754518995328385115711485521672981486720518408884574831420064453445283398397360583513483342223879638128446606849550163911280675129788229787940295331919867766322120581428203067651708547191845193646047430067271507772176482423434517647077960636574439889023556672999903585427674661905610080196543755801247320724151574741641752791727942084079911049483403175805116231019122648795968309023271320299216092250085027299413635399647885887621028522823547794370178648013366700210553864972293462356514911506379999455913815649179361642350679231140044786887037543838697973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [173312598944808520985650616545662089732353391921300683135214993952711312680864305002587392824009974058010519166325246731187500833,38032207385335369303941545436150985015784243564668282021792354762569536971784245642672699026667277638321737676580,325632206422375808689896948519149798637913529314979510322970635244845274834436356714556239181061334752336061172363561801170925353,45369979363378904046457657533008215194315233219223774767391150170712079929108798438771208813830214566296208907891173039912859,81210061213690066640407754305167708030678631858350794450131448823942606231858513920299774947058890652,169927165973845691978532718479258603163475345212317843964757869956918942396189665702739498071414259520509134709340325326251734941,8385593181888426352622622215572392377523090452740226744002254189932465483407522602228678290981410164617361311,2667478172910197740606412977864125781309003711186698401534232744503359919584997491688786180881433446541581729945508142121940057962400,5013505148093943382469519259302586091265674423462812506452652490494715721711567401134782790198281011286247728270910011300,303082807343626236719224181391418996645,2482854357758986143294029142626666480416680,931954771153437256247636700755485462166579157456141101660975118384832839365660441712008053820021565212933391719072163613871255509645601024078429976818464682,2177945404152109065830500916058021631113131,2532120711931632007668874816900589209456045573612662083230692261890441289703549127722889658902389356796810546884586354606,21410093020447063983556725338844909399204476848,1436881191855509914873668373020033527837861288543008689,480543578302142455318411285328038139053191887082474719963338880948,32454083900935960922952936200878006,305742967166552378994747330944114767799,91719977964977550671172294923976813713726249777083,6866388230565548155967895243332806528232885818995958200254,1392043343657764093597126826491388254785868979971948697079961279510390652236293224647030373192394599940436405488279443881852223469503,200729086443532682775623195612926130114,265863855316467392913848125915469985733,309095714299355803710491274192035246601702727614424764412438376949269344296772593235149278913993628604574789814826953,460608559431332672772880330,60129681265033497163646827810336881817457111063867026232104587160886097459512810091734863299775246755605906569165,367550364733101961322962358148443420622,1140462713823551617693425733156004693793553121808594907,16994561803362384771152087640210168252171237346,265865153628366511802365025487315023843,77955806172419445481234255090642617664904072075903024855029567740745014651175364742221320040619142864085255185088265401397469425671983152240517410043903]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1766474742524554576568075348373107407373710621949004935119613252870596928108963522967559033385576371975806709568176775616705417025872844411349038967427193364523572108156912804252486424918610135000652529632276140455879039336935533222565379507495111427430022068265411513862089066220579069461173327992065320883606737393319636843431921648073145246124638560798596333918622144675749997009869540140810400479776564992263616241116290301534678346700879372634941377224641993391372204091052050861662862210985453951340345913726842711837286974178982978909407317820917630337285547234352326639128705198816639637267027040880906660093130106826212681367972653887558427852238603496824276531013410720422077651529531283367810760452062428020849236978779482137557795670535781260462964444587472633374430399278797999597227618487644964455996643248527035820105771396990237520715360016047517999922859833887365194458808502397333242492402699678372950869643671298718540888839014052833669386538991858923466402180305063149570884160428383704064096822023942226356048495152234843181985042656890201024662620822216000551958181316595778237914557660178448784960284977660379184253596929498019897833915949776005036844286412513195329736105206299279783428544414726379232332280414674218329820992417747845551385142818399896636138181142817976883024320874952745421371482860342535556404136711462446852060460288443920610680492950697174412025007688482623841781770132984982207305642821192415832854565512309310086966541762119747827589127902067406230065399145881964368503585523516044039707653416214855476457826455236067493421383612509027934125600576955596883051421805950535561097939051690996633075949255647684408132112996030244688751561409577275128049504134185625281332058254361863961939689684587798960703912245478089491970205194218214192695524416874140915192308837881056177122390621822629867527732233679085100462148724040089710223162112451345817563006076909898641115829553439616463095653444204527898931999996662923330514075016952731128954162643899996564319558949452974254301234536792819624321915566478475598706442852450277871666793768292332348021009006331719301283616895697663566654939983551819747926526394758455077432782007703162589400352592987680543840845837306741441280142399799829962289338104005548082899201144648823694094153523712830351711731596910051236810332387724703099249797127552593308636342904524737160650924820727319884528198910454089988869619310214647728158712989411113753849771448507182722861752872926363929458875680557320875120943476438422065838849326515026484806717342266505721125470905606506122421444183864200154500083080136308610787525298261894690851437316890052015373767583856289651260052597483333727840637267373261066585009208372451021924994832668619399852706495454063298545917654019484036771990851815439029677171866380153773192377580495230764148325337847847487984696128334494139277583802207953918146338950333218239152128308)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8825944916158520082851899341625313364655245524623852379140202838677093980350579530084466743293659880693544976,315253780981579327764040312446542484129481614469234080295997026880987144406103438368699764545495668839486035010369591,57271559985766713605001710313083835080173887712355059153531969819025595202399792420639923329611318116140733020271,57271468241340396966687677520648608509411679035333201721828922505629378952619073777997115607637930542346637785477,3379638226534150920811218050604724591085732684588867157865623727612327860222671245,35038498457974565760470210144928461345343609704773587152494821808291213657884068007771565326065438805899280625348538225768848,225985959678008653015776373927928543633,32454242386275208690022663064140178,57271468241340396966687677520648608502170477155759132776208241372562505867503052831387399247839692773136179247603,3843423173288431877743455881209066152459893929281969629046460170512281391234529112898244385253658474622300409901548157439]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1481688807054503453421559809930923216512760483808658389027757718319146194873308121386947283073027186954627680375424958465502405033383697682755259972637006268803966583517487195584024403047568847983077271923504930454957922433990288785641417088062956751275637947822893878288272182779778492885730763910187162565318431340089659213494429382960200233752319007144915531532571935595911897548460577139139821549497350223367989479340072435983402590065053773508891576163032120276017606957108731298755901799798241544810126290186195920010356807427913287377972630355136957550701430110018338470574779134387019562502639602212531829693020418276054133612692334078803899608589262116512673609768781693780262922203122076384944246062301602415846071272435937897407286194716320304764946172210818733854487597829032222556141056216882331600396805165275840600722644120093989074639951633684681820692437983948108188093352644959751424508811440499365965693003137107646484083234056991412973860254505721012726078059070756363257201701208413964377676729296100600849498720708797101430695456476780872369800650312896139045280657294711886362981458861222918245886391739427188220412380653876553472598955456545029795759209711985659684002227126244385901698775005195563642070005166682749704223734389326677159377546422805939369543550965276307799984037638691609686010255226747835155385499409578987472445604221619046598047018181688023140500867686571719780166907166887396443337308576957816511721916195073869330325982358722288868351186283012099208223997685182974219104166141950804452816915058201807082759315373748139273392530294619162765731318905804442527691183829450715412392951521601768816681517335088799698871542531249987556287216402707979998676982531072882126393814049703087200063964629479962692951400758016641823730048312750433571558014716330919842183580921903373470545069282447786627832949743691300931997446556699024428723380908276214988609453516950321031836797357339731344645926159938494098463345763925871746139227020560197070601310519494902360999152246595464279985280591429986067870824168297103774870041217966082881763025061726367745399412979637596080838589009680075208415188081408109021121402381335970931181114193064885559786964922161439105898421133558123348797897615728763357287312660519266488077577142519990917332551149986097035957354088168534506829039466914231752047053460566692484954076079655185236485149916101567942543446536383411322493743435663506122176728001449527606672201825753808875512375976815939121088511511973880857367296688368489421766632543179700097485263628146305892364803327863500359093834421546422892110470742833870554053294841314800798091670097989759186835616383267325670752906483669207951265372309327364281718456467265308987059688118364138198210791746816111700473041637175104774257780708342751382852177696105908674710143074598920967020642869091787505518646533328731706268715814739774166552469)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [265863855375888514799546365916219980394,6991146025554247676597616884844800842550107074677628463668901198310351286858505841845948910263168351797885839,3843429330152660319045009497155914811144529925437862515396052395730017222166294244893753134885431658712767264818907429887]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1920402032635296397603075320751264597812846762463015255844601294643077819347886616804061596419734214941869411928557053184974560991272763407226866443042864273340301087646897068460519788713806240598942405458066798936005573132105662288180580677970662807453770801821417048632738034633659075571498650938619455707289098143376344774404427185939982020852817093285063968189749090860186393874294378335384686681048335058026844045254244427973776424680477013585364017411369932869574012783803697631428780151644442493553493817685856596660705642749248927087618980600810162241668040538900473527285283596064477576411275870031109189505623010242472286713224393645615046878423673922038942179956962336473395820013205152387096593742598251008181356892748301271089698934065605463469035870318061974375520663153250294999511864681067569274017316537266241701786272393097214752514344578080413063293731339502341531329276963059180655835836860218379130056915734255538850030900934596246293336863230474352259720742804507557507232489979451199605047205320255536064151089052705308671438512705922288379639545553715764944666744017413751267466350680692247657638080343364157658910587768208014040425341225464149183895220883864073568920109704404309741839610200571022519042834687285730277416477570923296084470706085264429953888628619215542367189688805835012634350086183132216538503196415513692245502969674615243115600496933117294570864207076170371964036195129595632402807144950282703278999769630492114018699430116983166547123976206371725265194262656024627508211136085526096807426680781739090558339179872732118326620276587110314207638728691432266139178044496433687148870392484139330983702235653066120555854871921406670637635262158853536618019137708578123861950007515233571044315190497747641088827276560059781947437550726120179788014606750780580255147986103262560113036831305334494421247683811413199703495637242849723051066859473253154032272032629407574443505034232999041722292144643780127770080097667938502661037250292812967590142172139009410058598699427491323610871828393439296990097123105815589404314143310714780388300310086074107005395402298903616282496658222933615653051173837057229474030945728029066701021748806082743328810066896638612269385919955552713110149621490825989576580056301405013851349207333300598542121416363228081713553793321519985033499437011188987256942608659608781574486616006402701627083461331045562548055930686776963487108958901508775698363160407764051181845276303177398395166949419313592047676515187447992699426901211846961669405034966098651918435361721272730548182502617530474440697843925000349134333540545167633695382713240891487516818657891573929434384984454349183366128749015943694140533124358525147364218665567502382983214757602750647937)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20743062246510146905003956832111325537326794918823921524867415747361226150104997055284629513085033363743989514681097637706760,20743062246510146905003956832111325537326794918823921524867415747361226150104997055284629513085033363743989514681097369271306,20743062246510146905003956832111325537326794918823921524867415747361226150104997055284629513085023460222346867889615298214923,2532112090638445667114740824232339543130712270364248233016041961347805926526488898350174338760595885196273377447591918605,2532112090638445667114740824232339543130712270364248233016041961347805926526488898350174338839828885479887538611128744974,765283921132798781384081799662280812976950852319627972349429583963703570054199255202592850878701837585928362589731971019034816390286932514552847,20743062246510146905003956832111325537326794918823921524867414101856668828898954900359009080388708241658255747079768480267280,2532112091540322743996344518181151745514675925043420737726429433813997205404195606080929682576956201660830354142316837905,2532112091540322743996344518181152740161148744616705048490925727455677406316497200776364563504909987979824379209067904018,19444339015699875377924481984373712062969824037330483938365799297899440514377103226742465400583961715848135667397710602716463451380759571,19445154180589946988277884894139896563718165818404385327975914714553533109883244227712155140176813147221762707114910975020322059530124308,20743142959058417560886982447177841247858028810040302835549486190571408388191778090289936644365375197251529585974312473574421,2532112090638445667114740824252709902894057131226932689900135742958320610463148260856535743333372698477520905672962718742,2532112091540322743996344518181151745514675925043420737726431241938065052753861958383458870869468947789457883112059026456,2532112090638445667114740824232339543130712270364248233016041358746039329405135570114389873173036915516148289959513668633,309095714189263387098967385770549260636073275190948270631841059734839590640440539349386515964402587959967627255856154,2989183884534023868768483016992055674289288,113764010150566071319291589447691096455881244806657847956751028793389002222281726661085607396560673145082725774294281924198516919404513017932025954417945,2532112090638445667114740824232339543130712270364248233016041961347805926526488898350174501109012861342270958506826906923,315253780981599486013966482544642426097785284977406185676894841368967079242982530090402902341536506371494195390168545,104176193823911691846319027689902732366886910882729525032602040191247112723451961114146663305800957410,168166896007525231427820977816299322851,1548858592212546175086261060725649089240306208763809413185017820573191830834051220358376786436325359454193467761580471944254121960977906316459502,168165597774854272692385062246007979504,27941612641808334793453669719828859960410766406044340592431652761042959871]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 280070526502347347923918927979197978597480371383989556903371903472065405840226281210174733082366157563367911826678299591794628863381216021641687937829767388453221887189089246458875353411931177552336463039374096681978840783618353097105990503366713354336463114187177331579983432732948068613185069483770483732405928505721995912732619572694272488320664133727738851980288331375079592579104640414224286759196433052816347938716328821341507665214507776869104740449042490990266329115266773309102437939116497057896886764185802674650743913733114922221759266964121280037623176499746295811962751777347446675372435119065082663499749729667657716877530918566706876780843029372290739227220156347023755189845507839661154059966406687677039258247706350923548694448776702492719290325471396990271653694961690009007416571170078557079937071753467571339607116557860232538384560749754068388737420434480722831685037972210737936825013266967944627979065948895245160351911561073514523484806708550893910049475518975187319434774458503367239218890028898209870094759161480812993720352510449856228636898299751766335448642601190424753407132178159754485173927813132202504510893334249835215611607394269407785777936786078807994279049723833209762745253952066094446432269335728330848558194676017129094508887061893692137687351627859501233094094888417215484222119392114901454949768858827690802826212435590764601421681115637813699287541921125282347872892667567267899821705331644029483950187785308483705348332329212863109861081265634359873860723492082923817357453644259050109254631365620680102870864845072429279531225797531813004146050220165433231314356463088652675598675320963882982830439602340137182724214575008000242148902983640836019248436831170700527554736699344092551770381350178733538602261051702301977826767645951673966464422120249458329959284817771789025229520389225260812552914799574675640172555465716639260288423023582805989559725410237942564728104724441282856197959662828284212905518284680189587068887084753243930432160705122433788823607168024885145034745393886909427031861771939704759233431018778609409908662653870672919656989396399265907273190071971016258407289203004295601603216579648928361633304837704110217383179853719909057203894256247977218468992420181695667287088657031068993659040009407716223965733648656648542883124805234803359190075252818948233317440948196357401524597001411189615763416326477294748641372192595287433579471962189836578261824000732491991852930883637600284645861433374074105952318971175235062741227814389238421855294721769683159511734048891293782675746284196640880411787478877597552825304535667386873690646199956639009541555748721617317106713126722860267150386959947770396557768996350730365208388416686323420105810190375775644592140809198792206016138031800490026651887210397161274564968112063738221569577785791036599289948471451401513263140391453932876808912922742145532250689997210008031289664541924910280795582506475262)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [50825325649983562652497027103362544207850915475905882339425794,319035247173919140918676326174394695171,1393964738477470030268960284985138249743876,527039564287199653530040140756630367879240602060585678972288458998958665055537872667412434483124942701084288498122248,2661932833521885486483734304308874098823486856864200517569184756175787258945210913322253289182753027145747880928500452772808333835820,185632118034043789746068620364644018324389403573896,309095714189263387098967385770549260636073275190948270631841059734839590640440539349386515961984736320738368369573515,335792636662681930708026726229198152765899215501253597284328592455302236589490893333310341876529085480098901338851642715330952851,101031632342183960543217971448179867296,309095714189263387098967385764083876333781357902573699737966563453150182387088978922602546274339442483750552698207905,2750661649166793144297521746737175614716318899540045482580467927827804907358723013723559752514418854932499014456917373146766524923554,14117814964212909890704627625737894,329669314529129430118718044039682735783,1393964741803854533537697172403905852882604,7963589437640412614757743783187830977289765341948574823196638216791580107140672815345789544808032407757373101,2532112090638445667114740824232339543130712270364248233016041961347805926526488898350174501109012861047123053327474081454,2532112090638445667114740824232339543130712270364248233016041961347805926526488898350174501109011650792939689415152877232,2532112090638445667114740824232339543130712270364248233016041760480550394152704455610230600633387236530296571480412110513,2834731813458022520001603996029701551942852197435393319776160275387555080945063783082046043827363276273386329479349124786,1077385854023256846051257243850746260333880756619616262543677851270977096921301531913690692085424622517939,38483127561227945283696325710248722288109718581598671789401463781921067209262843563582805626214897029196627951286,93418447403906101243174047810337013302850445839798336468436228511194283453881745019847760117029032908438520823941874067244847265035218697912,289743229980764916210241347318495989784148693640984355484929670362166173970358121793604871639370347775799430793991497454236843707,562244016509688836479596885236231960867091738959773411904245839189338707826891871776411481398341397495485,4605889544778917881615594339201525196905069189680420587541031708044252640550481914159780044900751349003697855,562241828791708734750440973182786063436213822894996063426227558104444865230149219824440090266165705817792,4418377247255299931317184697124472048888978089899021004507449380889191986467875739371824293478369499149020153524686798529,562241828791708734750440973182784738300915239106748875953102000915557994617226563110221499061514736352962,4418377246503509428501523175734684620868554480448295963637597000169313453209904237179291282295849812207294783206574898883,4605902984888343053979709160213768127714058091185717501402190627649220273041023564076688913225021729177452228,4605902984888276263644117105083971557916826524494572945856499108931434415267970132622632272941099387944287941,562241828791708734750440973188214480186862311449599547085072582379510331067812449620898960118862118502086,562241828791708734750440973188211388204498949277022776314446282272107632970992917287722247308009856417479,562241828791708734750440973188213155051563727661352359611947025190623460454889792906680368914211149037256,82372691348105340646519387016755170438274029602443089849463758126211658568287555984130172847256732609081744932554,1392043343244583930656859987643188196685011120208809326826676543713312221388005079089764508774312175255138493491111954871395278765771,93418447442726862889759551005277347099085958261933717341203965024483548110649000059913221809268172620707304744444776509264431972298631790284,4741158481264373002211247502853452194620190739697966270098225706482410333086655142042072347170626532337013800883101744845,5659073775682371105878430663322443598613426369979706787973931142138541854993552967930896744732056568602961968181303951054,75759195452936011969751528480115467359590485929267117809847819346281259027728926867395251589516263329911627955919,21156323113379946409381178777546641813029720054749037997374686917132264457749142914315009524384467167688966201293408271711952,113764010150566071319302682834400784394881232063341333845990998227575045965055179912398484041776428254258543407006222049723409985487264759891546979024593,336451048407597017561012495731482670713848755199368599282484512052425051712791058033540201999098498386477445124906232845141393106,93418447409452795548386862519903312926008255107570401506585469716274204284968736472638175968061412235476432304829977180844277800588716130003,1148880900271105940378479607510,7871849491906650334021797849127770341305462467184332639346303448032302321307717836650609122277853498768998103,309095714189263387098967385780497000329680473996054329083676291241598957112361591718100609071847083165449345455734491,329669314529129426577015239489002946269,2750661649166793144297521746737175614716318889096075340891446302146723446961919382824300141864002520395665452610157278061745571741406,1484780446695798893356879392169378666016775581844160223,36997412994932236559298088749154017,335774127095555803747256072599752882655800646916509458322811026344521684889419786239190180594797511108520436874081717283450896098,91605277188717517923827951332857501565724270106880457574727397,20447125212251384746016666298662632,6269205881919887678105932920939157285049062903566172421527636251210035048326643018888292285907148352236270179696149382333012968011676655244800016112,20446788380123513772234119324679921,5003424392574366982985378393527163306710133636617820849808497409200275595136648767986613488575123521574903242102726049522,4605885061461677955075612452217020892824512048251919190167948310984307222832923290621429578449417577674424052,33055380998486231045448810880668690866268645672706085690985907926891712226147899287985305271305879052392400694698577783537398,1238086334658776081172139458295,33055330551603068393283040853246403060330404935003078010780124454206707401810640795202625861344290470855337590336497626758916,492562808865350003636186262673056518199329751714913058856894740622980582909884361323034979500446746941987264842022672,18172360150734408552670984233805361594266866507162210560859387808165838659315144529337245118361583581804689948264459926882441764221861650,184603954992536402749774760248876284843614098686330922632808564150371676483999984560840953816407626902215747686619033288131288589073211571994,74707048357931548990663674435127323203150794646249926303889970371147184010229470227504479486757535542644551302940,336462947415035242787327267894471463441092880983949372916608677335177613196760317068246527368452650285792353940140973434568032038,3733810924949907868757052735283,42594318065882007304180127646891828,1128483151170235842136918090746246296408691574833266485,85080409446551664247694254940508438335,296525085796580175367963915453017692067772282745247673539453286705745847304243231672214698884807550478790652828971378842257178435,16713943599743635205442305239334726,12751201039044093908955712639055367822805086601679470706503,5094200457986778225857494850717232911366269131394274539293624414324580288894770039160161549541347855402505688576908443464,422397307127791741130173053754440412811168868552560990466000822978684013803542508980652131872496964457025632594153695329236416347626057948838994546994036572,142239728511918393903667280957626138462,123349155658245250209029306062217401558505195384834099493218878903238325971595496970633057,2495986956859019018728628862821,2495986961581385501598274076529,11240925971376117522942196983607822287526215539,31154794641331103671276123631868616486785517726920104438120161288850425546975520354578084159731186821272006604955549161340790,249915309659224616934046468297003417463,11630811632072954832725995251669426379695552782073665099075023144804548082097758890173009366230984206531117377722723192964602516293664645,2119589106535467833140787855239,20446788387380020799519417174900616,1219547660656269109293522265778253624304697592748990327229685143161239971988073241600175314214381971506488580496003091740193694553912935891189646,16713963406784263807555500644286351,577734525905228721587805137794471228449126023474298777,101482102326819632551816543508474071725858015848252659490693083321951144976910980565063167699865696008678495018184109120786292957305687175061630319968165,2750797045741469686147395837425997308879548036277743374784453829484305903949128721717815665939177944633921857706437612160097078853546,335790654997737998797197786508107083835357883616274411713075621495794140423266866935376574252980855596081593937247609712850091965,324942972912655135286252240108171400495087398318582114092975414636496525555402775826490894595450323955367949683406101308736913375,831382303365422674487700344538894801594942218017961517777576248871471192688419684434015641312782905409223783834866493918035756902176201795748479076973789180,9833619865306446844547916769624614804984073792614849167358,457057254838738063890115396357438127722839739570796372408475211654313687040368238408542356464943963355769375036721013182987674156838786136496156587483855186954666754047]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 921708307971923842204123582609110967702388017936628625825685846303989019818123172134892385775328013157245013210858007493900411518731238606284049466529811797342569417033534493064575231872956501375561540556770228670029359840370138129855688666761268777487426939799175125609803261651595996300434218183010859010907393775827973010100428109526917556520900198275024559859995211485626141030256357314407314531374175285189145064787114924004686220454241939838766071616084929622699038712305428169688406527532674308125983379784796913898124797300809927204629735007990409887623466583181382631997295783928462692803381486091061189840518184825885094979525200930927855661076304909831144459714163371935392789451873722730000681545235645613406213100759420033310769413876086640586932972330051860460737210519093221391117853951318068558175760152519350459440074656291179779251965155333124124988958051778027638421387915795434755390067677989904641946033141609244901502265970304755954331276606305464791908324508059316635040642024857038929744294329878483920222579524924277003989047416575652109959118428975571184711101563335594886908212347341698247429509240126856296817616220766918962543236178107579763681271724226478207609008693685824154743480856632265612944313372022228759718124162446993171523130786691788261787623970250445936437164868057646350718230179532721800211020456463873330356805338335954498820297535156622992543300835254375115013900829869571610365730524779337437600590208676310843398418659818016142060242475042918713668195677978321591860624350350637463164647193340788914163766760776941294293377110634195884754841174243364462486379195842472734677710921026383378941733633598742108534020494303082258267841855229235750616116404439005654106909002236370423712495022805957527913382152902098191720642408085290982562742046109597913255401081428520462138382585207872823744485115263715742463301239514366504003620966042327660900015307058256908261130108632686412045226801222908713426270811789440595066990677177818612212262414602248419141606742340738563727589523900568282766350481515386746991578190069630228117541378976310120436976538357101460532423903005680543978466705220188489732957062225924708088190730954248504010825606574809743412644885222666761562398920456228678763361248612009382195733656314246795890402817612004985743276247387358478453375792044859995104272753533964931448399101740010910069890038272228735594976848213964440743240638391416058314032729572617018467174252398313292423542953059935013486987733646122905257683052084014027155815279688971537475738118364872409186494017671060690949989768854295160792668916711519443516997565026808731815983831762380150823960520438242999988837708613384213738711126862559419764845655682809795415187340590092898351983943962406811508291875460068662868901116890591139833910134531629266991940530639752011873485620735710514170767059574086448624909231202971160863370547007939626888237236419376189472299327842115248395845033124483313779287508272622202247848183551093486299845826310622392669129957804148733473645265519345421160946385536068095209221834086159595751114971615698188001616834952595276566260427648685275257005121078286210834809144688310680678383890574124942194595113924660659474207830159340781790433769002097910722249422785)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [335774127095555803747256072599752882655800646916509458322811026344521684889434752015956449040679916841207451612202994032690970735,12163249579218600082318754576140657083899390040127454855502,591067824484807961719074665067039678424566588216443258885147615067574452694688139040294171048333194640285164216893790,2218305682462575298787079108550149828373982369747809212896764076010085415749945132908190019667740154370440306035905558094282936664418,257435478056224131449083136084995930835145365708194150,93791043221411095859190495163484109935117593100602609794370126762662649054976301680822800781626372723527043665735937828210441471953144496622,1392043343244583934351700092427163740904303375581085663169336353656207313997509516939408892615036386754050048744224975658822070813178,28796494829193199584869688068645928075021820314592032115621343148702860247937781581376168577719013377839457649177033809007866408607647765043205379795952323658891775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1099916486403251462131949011303829144109113446984278731425215203796307721850321598955019981072392379069180058371863300381429624888763820260663953693256285772497525465216297202616614754341602147387106703334367319854686297828244960570381243824896736783520825803206372600452290014596337928594850781436628249681140785619568144628338230818183780825691199749754519310438925866100695407586638018561227891811013581317391288534059993048985054192480076383251647895077641473982395064147589903319870694649825533494884466269629189244965354991882036030676248145549766128985366153201320091537902350550942925602647506039135628824312257358954669695164232208302016885802303964772056501229248430593984657356152802986088610165878224621297598242475054742973338035614586418092868477023763368048294251903603320607217646367027885495279481819754479393423105779380310341682481421569823241460995135942704840332496239439551215725411514869383911839783381770390216711123275465979125646290881077424250265128361146779494840854090318329661999519390675159239146828262169087341598258912119480756322148624790274593177000267944287773701408374598215968384744066075130264785858626675402464910756088536093704362007907452142934584598497652220408597951015211920448867429076011078547098773039485565482802082165684024176431466544127391398094100374735622431302642103580666103780124688008323402666050938084262649134011928116884391056414334138979912131701812103014748347667651465072937805570343490321587803713831029965794615136591854641278124371129793089636942544313087593005620817171342243250514873883844040360181163873211483615136631586190397817803594466920197335568571344058231294237902321708834290419653303599349486894268419190585322447806343605336336707185129494982575896233500482358638200254038081322211588048183005956343344335189607093385188534975618452412479863230714008032461014509710897098080404604837940602608767569191720019008982847093751341985433257450944285620567742744456738483269145334026807141279095738532171760882982478424689784127963381291951889720776550170107211559028458282669955810430714784694044044666804606989398684894927369188079515467038188630858477762057817373665014080334853654191093002365146018312899950266719887636228177775091207829834368045448850993605918567564312253275700823376339690306956420237274971922750976991073546591460044977767994609464117000246045569240427526008898175252368007618839037601638851444772106399409145947922311338857746052049902911343374959795062961150806829238258344760677046923328229836531408182890911512378267137368727915575945421627983240183743160976566085553523015916438414138871590491143909184775605655292234101510060504683839852539095627216523702952064785116769965807108617782407141287518191892365269194943167731909972092765445820645405070974976700092061117760989230044531091553579852641596166316293781)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [17363168881202524053937175134749368,20446709151960999489866734108459746,1089506927377726345251406332647,37731410423494065807979417209533325234651189324684595278613426557108529416648762011139711252533273858442640081640,265865153628366513721258765711646933739,46361563316564276816420488857074321867401079531626716407462707309896476906421686535500473127296607252205528159629640332329710,38944732301690762330129607892681460,168165597764939870274099574724061053685,17363782899462009602582123140399863,10055260174329265215641065580152975751317325416036259643397476927003922755739062988689606582226564018522407680,493794121559011969944605882996925477764132259903317323177774991543719519934874598275006441733088955681385900897583876,11419293798740444125237905981873689285548851975,32454083908189515840640709906940683,527039564287199653530040140756629942920420427682351415339996341354197837029041830011892160649160312315771899858764559,1077385854023265000660789702892527611361702123674785222557074823343075534548534559985177449339655393755922,39668119465881419784873703816061051753313856330605272141497606276466130218743265311561744185119536982626914217739104672662292,270789267878732336277719617742938211471433394744590794516307569165090679237754072564706566255939943260039709051833392044699665173,25513206811893698815533209995205753295074433836579854380811030,169927165903221288456687531513743524507264503416605405524358785750803451810315203877859322779032172252318405553023816993142326039,4605885063922401823017790893089895111776979595794091794274328302987314488046642390342832323948763370571809572,960919127430011027102270245248522066638672876851881338923686494430828630191127469351717451250395936572197,671103149442766968149935381122780030895243224389990704719682289113471257256078506309875571643583285127471133448323878,4317508110640904698101484118683006172889500739404150533058785371201426609557181171736870803522011834687690297150187619238,4035080688291776261863861457443945463960464655902570266526945674934045626139607078253979814257234459043669969604110828457,4605885061461677955075612452091036384311040608622830159939562100242257047091766094006794620069116789792031658,4605885061461677955075612452091036384311040608622829939221289906958760616800861758606706251085643950751597484,562241828791708734750440973155644089881718824294779045315098865617334557048867482862404288866428016247725,562241828791708734750440973155644089881718824294779072258247059064448055166151111391897380102592652231598,2532112090638445667114740857708995244020939968938217767597998106142231690439110158855219876769479309549592793719039443888,562241828791708734750440973174643438310241090063090837937960021691846666473654375129751785487121086792629,7358105801924941117982263873102262310630797924794190915082311855518810310987983938210864390641974045879419830,562241828791708734750440973171023058206105673452056725411669221201849741441744313199618145545551792423863,93418447403906101243174047808382970798657492464097227979884263739059880703395504696579530064762962616600573402413126057038355542842263323577,11403619067859631499410894507859249365070494689633810249096715538698989358679754144100372166812381312929699626007122736558809044744258490,4605885061461677955075612452194788811690933858757259985726386188127455586520079752867297934508203695344305084,3792988604154336254444230251265187774298089164575935063071264212751859783017263992931652757940883665975326892682725409728,344805285628875187173249580293464150564507994661238496567409668094067871667573425509401454716140601256932248492557249,562241828791708734750440973171023058206117193390126854268548377805701565287222081373505437999586072445890,11403619067859631499410894507859249365070494685557748335526622779574790134088284342238221486134793686166479488357361480332626980373644228,310328530207030017862505420205838488485068651326813747247721145309565231731596499037829309580914512196711586637923269,4605885061461677955075612452091036384973702624310881058119388776653426876082508272360637794838387256362910662,309095714189263387098967385770549260636073275190948270631841059734839590640440539349386535779908648778435020412011463,296527564756472991857303742572472537693256899752293167857354312901075624231432569894066740507164712004309000301852143932235957197,12388500744503645983629732899034083354909020279990479625478308894109975894261345474680521374696272409943697979627360850295865537044343567058596905936,562241828791708734750501770521228663454376465754888581022572190978677688884052063982471104699368275559377,2532112091540322743996344518197462458006201129382311950302222888404598955349912860575738908149782276668674121506939323347,309095714189263387098967385773533989286014208412690183450829129051678260626447886906279344166179066074687450971751389,4605885061461677955075612452091036384311040608622830159939559907855947578885368434491592510065226962234885092,506202039960177104911532291600363276999780698206245647996458977566370369688563020613165538889786950207346609602050616255047974344917992398124407423036933094,20743062246510146905010679895261649652539729132859040912195710567199907844255435793290520118252036240590040313459620505043967]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 488557814353311520138138630313670078555952578238820428523300535936983702363760764097772137091110076223077582106031728887614794475420665489161793196872477898896290302804212738268889411587555193477268741538976939949175280381732241510349193967025981292389431100488398124463271006984779382146934501965966198908845611931945423016415196490130898078159101310632742486681945405692228900774346110734810256187569195988777873819122532739864337627929571305609883283401193021549633821497229893387356560863155761369106370229320999719306524161109190631157897060820144032553671521296977116842526021260672722724070019564143815406724584832634818410926264890322104802150404631400090226170105258061483117133223445107760529525966618854914155757072555306316214606481214023779488868852408261681598152672162707988062969515567143334900840173350491296740117008668541090354065893318577793637930345795843108385641952906682486489759965468073747525660528843018891734708108625230273028422165541773800521598735884507678047049017948017217867774316474578389657283068340299296810133855435692895618658811383345973901847062222982320125723137585179270926405004764907580702866621551498927115782224914761436126712301904724531330674983276008368554366271841994349699343025952485800489930535919212598258037269618793059741222838667383756808570824211286610041854319398425979074299668132239788402417758796114545014022485280339735740583446405832794444267735577772498576359901613972623058827619754782310001765920671133279045611327269409461371871716307634463579020141940811830879309877187359259066047826787916807374640401111219075744872972329669403744074198087625904077064003817460628356358430839218099458230436075664156757104082611025236951063301779630566993760149649932289823259569346432822831435488187540670228189042389869956074223475460782451257430591577733047041648023546911891525850039483781062398546987779731202860740091779510399669596703907538018996878513889255068293317597930440778823431121300886354118588442215429455624363837538166255563367096216735629465772981541963648428262466214042099434406693033405270804792438433643315917423271730701285700270278178569052329362037318092324979629068727337889458846135001837465907877419079525444677195585135470327170552388679621822717358423966130290594900011656564610529792273474747651193710072600527229855505417480428471196441716780312024214418975434385866195575785861514310864200896876952580312814325233807472224141833256973775277417693635157122320703994862046895200533040701484072176149435738885017532432921415290870691929191768716636438052124985915006313756487658627848992830537273688522642949153321874694963746908634749986213963605880969968899144216011604854514005332884196498216186579919268025387111374846817233994399179037172629593129350306163382614702731373541758996477989517061895055931837911689875999808450189234624876892959800646515321382054959446654563314245976583258796073827297878091639970368634694855891080988491690506087173890035653882390924223990558831313717856085339096699990073270648594102822743654325661246984980337535951385547471911166033946669594746694243054060479493731106183256693667480321705883915490398480210652879943770673796091524)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8378056120748948078609123426014841942216736440282747824715060973101136581682770626848250078021060]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 453 s26 17408 (Replay.Compact.unpack 453 17408 9118214382928135383402676668108301259851634526483731453087068261167799506088484017956256002688170681606221153403480180250306042034171621936506600364458335967966517586971222507051275389910859342459909053409225216598208898948575062084525756964444381249453579678045079102439997225314402833857838092604800603916529382300779904028220012274899575968588361293157977976134369101615827841324006684671182252719927048967375095155310978344392736827416943058324888252275183320943020061958996911230053192027065976329111188148340403545719468455592756652141458392626844829846094142224867653392362515183202620431076651176688671514722100710318242678633871729701245826684136224767005184627715267509235939208162938277385451496384372020270761160985399664469754340921983559256026205570875674533179455104358737304210401258315971355017198168609752674006630993485704988922977609129797848722819721548399160456542748116094157285869604204942174196834413036660063054426623697184776950833037043343992033287809377581827523942557697002322238461296505843202902867219286795813217081266689037717401790377908015928792564565907702297003570400890872800213504689736576050085980218849134051606563485615444262393112630797301412866018453191823342655281176394750560876501297501505322907568611643499544284993609412977911730306465883663431912043427972170482382094752240700410157295551370045001864234441656311659527162032828157921021077972462827565309703034696022348964769884335387444847799402284425528921893897793020252596022067332279652881679860440036928005520203381779727269037771486309547255499298766652265866356641624456252148021935901517690072461275009118299656659111104355241823905050504088030310330357117070392779551277231470517377731112628901760709059519387482059571804840249131559240419507944012803403740181305309692610468147792815958848641588841240639604923337594751211660627056883018950416560933395617209797133131915522188811994264698555771520239021618426784727378729610219001891557217827761548770207277657295534675585351824625450919778706555341338481755764778582305066179865508829816198644111880177898591111180889490742354382156365985962760957277026199363095878777819321064620024351928008218745307977200773079130485667764777827849511256066156441763625902235115696146558038717137291721400631705854801155053745386456471845851110855900436301046792428701059153627340109413536464023141864653416053658715583487739624037882211252577223457905409673521232875354444382691657270727539615609782354572739832)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036752401787999953062405875313843121009309168299784444223605220361437192 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17860
  rw [show get s27 17860 = 3622036752401787999953062405875313843121009309168299784444223605220361437192 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036752401787999953062405875313843121009309168299784444223605220361437192)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b106 : f 106 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036752401787999953062405875313843121009309168299784444223605220361437192 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036752401787999953062405875313843121009309168299784444223605220361437192 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=78 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=138 ∨ z.val=152 ∨ z.val=155 ∨ z.val=193 ∨ z.val=205 ∨ z.val=212 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b63,b65,b69,b76,b77,b96,b102,b106,b112,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b69 : total t p u 69 = false := by
    have eq : total t p u 69 = true ↔ (∃ i, q i = (fun h : Fin 6 => (4 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 4 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 4 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b63 b65 b69 b76 b77 b96 b102 b106 b112 b113 b120 b125
