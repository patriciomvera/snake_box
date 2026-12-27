import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 20341569134595)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (leaf 4342021)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4342039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 51131384569883) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 29140078338053) (.fork (leaf 723006552590849306451524206596) (leaf 723006552590849304252500951044)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 30, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 732891937394506634678946267144)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4358443) (leaf 59926403964965)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004)))) (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4374829)) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 32439015923739) (leaf 67623924949019)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377)))) (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511778662864833232900)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 52232238784527)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4342095) (.fork (leaf 831958574674898568059785117712) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 63228026216531) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 4243795)) (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 51132995625029)))) (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317923927)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4325719) (.fork (leaf 4391255) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 52232909938767)))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4211039) (leaf 4260191)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391263) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4260199) (leaf 4309351)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391271) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 891386950410734484999266664488) (leaf 4260201))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 59930565173291)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679355675726399020826668) (.fork (leaf 4227437) (leaf 4243821)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 38, 22, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377431) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002875)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4391293) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 118209782145159)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 103914386186381) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 1025081454921766890906921844766) (leaf 4538783)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 100617059360903) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (leaf 131403384971407)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 136902151184567) (leaf 103916399648923)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 139101174472891))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4440509) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115288539201)) (.fork (leaf 141300197695553) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 112713432342661)) (.fork (leaf 114912724066501) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410282221643) (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 132507057660109))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 131406606491847) (leaf 122609439662223)))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057491022556762914902)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4407767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930389) (leaf 136904298930377)))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 138003676356763) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 123710025195727)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))) (.fork (.fork (leaf 4522463) (leaf 123710025212121)) (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 131407546245347) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 139104396091627)) (.fork (leaf 132507057873101) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028069) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139104664527069)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304358985967)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 111611906449451) (.fork (leaf 138002199175241) (leaf 138002333392971))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 20 36 (by decide)),⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(uniqueC h sub rfl (by decide) 36 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 11 0 (by decide)),⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 21 0 (by decide))⟩,⟨(jointC h 4 1 21 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 1597451))) (.fork (.fork (leaf 13422362635) (leaf 14362001419)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 17046683659)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 0 47 0 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 7 0 8 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 21 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 13422362643)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 0 19 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 0 21 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 14362501206)) (.fork (leaf 15033589856) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 17046683667)) (.fork (leaf 17046855806) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 123155503644696)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 47 0 (by decide)),⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩,⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 21 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 1597475)) (.fork (leaf 13422362659) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033172003) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 21 0 (by decide)),(jointC h 16 1 21 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046683683) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 62 0 (by decide)),(jointC h 19 0 21 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 19 0 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 25 0 (by decide)),(jointC h 21 0 26 0 (by decide))⟩,⟨(jointC h 21 0 32 0 (by decide)),⟨(jointC h 21 0 32 1 (by decide)),(jointC h 21 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 123156845821996)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 21 0 42 0 (by decide)),(jointC h 21 0 47 0 (by decide))⟩,⟨(jointC h 21 0 59 0 (by decide)),⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 15033172035) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 123158724870216) (leaf 138551887888456)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 25 0 62 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139651399532616) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2695179)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3743883)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 30669930512) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2301971) (leaf 2302099)))) (.fork (.fork (leaf 2433043) (leaf 2433171)) (.fork (leaf 2465811) (.fork (leaf 2482195) (leaf 2531347))))) (.fork (.fork (.fork (leaf 2531475) (leaf 2793619)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3137683) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3596435) (leaf 3940371)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 0 21 0 (by decide)),⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071443)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 19932577816)))) (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 22080061464) (leaf 23019585560))))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 29462036504)))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159656984) (leaf 34293874712)) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3596451) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 22080192552)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 25301418024))))) (.fork (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26912030760) (.fork (leaf 29462167592) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34159788072) (.fork (leaf 34294005800) (leaf 18858999852)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 19 0 61 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 21 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932741676) (leaf 20738048044)) (.fork (leaf 22080225324) (.fork (leaf 22885531692) (leaf 23019749420)))) (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28925329452))))) (.fork (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 30670159916) (.fork (leaf 30938595372) (leaf 32280772652)))) (.fork (.fork (leaf 33354514476) (leaf 33891385388)) (.fork (leaf 34159820844) (.fork (leaf 34294038572) (leaf 18859016238)))))) :=
  ⟨⟨⟨⟨(endpointC h 21 0 19 0 (by decide)),(endpointC h 21 0 25 0 (by decide))⟩,⟨(endpointC h 21 0 35 0 (by decide)),⟨(endpointC h 21 0 41 0 (by decide)),(endpointC h 21 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 26 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩,⟨(endpointC h 21 0 35 1 (by decide)),⟨(endpointC h 21 0 37 1 (by decide)),(endpointC h 21 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 55 1 (by decide)),(endpointC h 21 0 59 1 (by decide))⟩,⟨(endpointC h 21 0 61 1 (by decide)),⟨(endpointC h 21 0 62 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 22080241710) (leaf 22482894894)))) (.fork (.fork (leaf 23019765806) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 25704120366) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (leaf 22080290868)) (.fork (leaf 23019814964) (.fork (leaf 25301516340) (leaf 25569951796)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 29462265908)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 34294104116)) (.fork (leaf 19932823606) (.fork (leaf 20738129974) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 1 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2531523)) (.fork (leaf 2629699) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 1 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20738277448) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 33354743880) (leaf 18859343958)) (.fork (leaf 19933085782) (.fork (leaf 20738392150) (leaf 25301794902))))) (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 30670504022) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20738474080) (.fork (leaf 21543780448) (leaf 22080651360)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 35 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 25 0 (by decide)),⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26912489568) (.fork (leaf 33354940512) (leaf 19933364344)))) (.fork (.fork (leaf 20201799800) (leaf 20738670712)) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 30670782584))))) (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 17517478012) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (leaf 20201832572) (leaf 20738703484)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23020404860)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩,⟨(endpointC h 47 0 7 1 (by decide)),⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 29462855804) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 18859671678))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20738719870) (.fork (leaf 22483550334) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 30939267198) (.fork (leaf 32281444478) (leaf 33355186302)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 25 0 (by decide)),⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 47 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4309253) (leaf 4342021)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))) (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 43433863536647)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4342039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (.fork (leaf 51131384569883) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 29140078338053) (.fork (leaf 723006552590849306451524206596) (leaf 723006552590849304252500951044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112224777) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 732891937394506634678946267144)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4358443) (leaf 59926403964965)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004)))) (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4374829)) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 32439015923739) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 35738356244527) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672701) (leaf 106107234672697)))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305)))))) (.fork (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377)))) (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 802244386511778662864833232900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 52232238784527)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4342095) (.fork (leaf 831958574674898568059785117712) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 63228026216531) (leaf 836910939368709853920291733522))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603603) (leaf 4243795)) (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 51132995625029)))) (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 65427317923927)))))) (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4325719) (.fork (leaf 4391255) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 51133398278171) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 52232909938767)))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4391263) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4276581) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4260199) (leaf 4309351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391271) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 891386950410734484999266664488) (leaf 4260201))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 59930565173291)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 901291679355675726399020826668) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 61030076637231)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 4334095)))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183123) (.fork (leaf 65428660183091) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377431) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 926053502972486242928262037558)) (.fork (leaf 926053502972490749277473914934) (.fork (leaf 4260215) (leaf 4325751)))) (.fork (.fork (leaf 70926621139061) (leaf 66528440393833)) (.fork (leaf 70926621139049) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4391293) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (leaf 114912723607693)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 118209782145159)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 103914386186381) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 1025081454921766890906921844766) (leaf 4538783)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 100617059360903) (.fork (leaf 1044890912811712427400822308902) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (leaf 131403384971407)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 136902151184567) (leaf 103916399648923)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 139101174472891))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4440509) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115288539201)) (.fork (leaf 141300197695553) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 112713432342661)) (.fork (leaf 114912724066501) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 119311441666247)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410282221643) (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 132507057660109))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 131406606491847) (leaf 122609439662223)))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 123709085573325))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057491022556762914902)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (.fork (leaf 136904298930389) (leaf 136904298930377)))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4473305)) (.fork (leaf 122610379350171) (.fork (leaf 138003676356763) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 123710025195727)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))) (.fork (.fork (leaf 4522463) (leaf 123710025212121)) (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 131407546245347) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 139104396091627)) (.fork (leaf 132507057873101) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520560))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028069) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 140204444672243)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139104664527069)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304358985967)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1237015) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 1466419)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 111611906449451) (.fork (leaf 138002199175241) (leaf 138002333392971))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 1597451))) (.fork (.fork (leaf 13422362635) (leaf 14362001419)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 17046683659)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 14362501206)) (.fork (leaf 15033589856) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 17046683667)) (.fork (leaf 17046855806) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 1597475)) (.fork (leaf 13422362659) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033172003) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17046683683) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 123156845821996)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 15033172035) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 123158724870216) (leaf 138551887888456)))))) (.fork (.fork (.fork (.fork (leaf 139651399532616) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2695179)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3743883)) (.fork (leaf 3940363) (leaf 3940491))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 25301221392)))) (.fork (.fork (leaf 25569656848) (leaf 25703874576)) (.fork (leaf 26911834128) (.fork (leaf 30669930512) (leaf 30938365968)))))) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2301971) (leaf 2302099)))) (.fork (.fork (leaf 2433043) (leaf 2433171)) (.fork (leaf 2465811) (.fork (leaf 2482195) (leaf 2531347))))) (.fork (.fork (.fork (leaf 2531475) (leaf 2793619)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121171)))) (.fork (.fork (leaf 3137683) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3596435) (leaf 3940371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071443)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 19932577816)))) (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 22080061464) (leaf 23019585560))))) (.fork (.fork (.fork (leaf 25301286936) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 29462036504)))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528)))))) (.fork (.fork (.fork (.fork (leaf 34159656984) (leaf 34293874712)) (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3596451) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18858967080) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 22080192552)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 25301418024))))) (.fork (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26912030760) (.fork (leaf 29462167592) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 34159788072) (.fork (leaf 34294005800) (leaf 18858999852)))))) (.fork (.fork (.fork (.fork (leaf 19932741676) (leaf 20738048044)) (.fork (leaf 22080225324) (.fork (leaf 22885531692) (leaf 23019749420)))) (.fork (.fork (leaf 25301450796) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 28925329452))))) (.fork (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 30670159916) (.fork (leaf 30938595372) (leaf 32280772652)))) (.fork (.fork (leaf 33354514476) (leaf 33891385388)) (.fork (leaf 34159820844) (.fork (leaf 34294038572) (leaf 18859016238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 22080241710) (leaf 22482894894)))) (.fork (.fork (leaf 23019765806) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 25704120366) (leaf 26912079918))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18859065396)))) (.fork (.fork (leaf 19932807220) (leaf 22080290868)) (.fork (leaf 23019814964) (.fork (leaf 25301516340) (leaf 25569951796)))))) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 29462265908)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 34294104116)) (.fork (leaf 19932823606) (.fork (leaf 20738129974) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 2302019)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2465987) (leaf 2482243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2531523)) (.fork (leaf 2629699) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3743939) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923)))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20738277448) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 33354743880) (leaf 18859343958)) (.fork (leaf 19933085782) (.fork (leaf 20738392150) (leaf 25301794902))))) (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 30670504022) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20738474080) (.fork (leaf 21543780448) (leaf 22080651360))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301876832) (leaf 25570312288)) (.fork (leaf 26912489568) (.fork (leaf 33354940512) (leaf 19933364344)))) (.fork (.fork (leaf 20201799800) (leaf 20738670712)) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 30670782584))))) (.fork (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 17517478012) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (leaf 20201832572) (leaf 20738703484)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23020404860)))))) (.fork (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 29462855804) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 18859671678))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20738719870) (.fork (leaf 22483550334) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 30939267198) (.fork (leaf 32281444478) (leaf 33355186302))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2795589178279578608743152335584827031729545696354209435651,285803329829589708179498105145958797317,42512821916204311943080085215842367,319035490701483669138864181300555681856,249914985269416724659593102111327424600,334986145461851586930232759772161773676,186104251976621770942652866670885539953,334985658515652789990457702792176603252,43242988661935772078342186262139131,32886730854116157514563312765433374896712696566015,41657524977320113908159717963498964063937754140931,186104251976636278052704415003095339271,43162096766047774152942870219264264,329669314667782341296265542130132848908,36997412993723310739679069849522446,291385510879342594234781967,319035409274727554664651217962120778002,37930847710031327006996,138792112405,139865002262,265863855316467392913848121517423464730,301753417009324239270164767464520618267,18824324462786328761422470980047138,265862475864980392987137256747411444004,45110475893359959425771834543509801,140940972330,484807885930895959371387179,139867361582,101210296623,8028965250185210511921116919888975413212123445,140938678582,265862476033365630199739766799394672953,43650142401897039155247632450916666,146314006843,43567507215594198805125342282715453,143085310270,3347527697054309484932488565055,2482854357434467581172826530653520412283200,11770930726237563674566579961427426444173328571537803186497,265862476152228425857607645678338052419,145240330564,266530984867979490978319874552641556808,186104251976636276724538841696008081737,147384406346,109266309451,249914984625695158819220811248368881997,42837716812101885105776616469958990,319035490404370804974719485047160705366,24016036927774563320228413881651558,42350800381901707335984980167823719,42918232394773811676058716882440553,2613538739826554216375616409903186559635823,184774861394688238846486656378275467633,265863855316467392913848121516618158451,265862475864986437616253342092771201397,138793685366,265865153450082596620216333023775822199,249914985269416724659593033935431438715,13551190471051286339550889463401435346963282741178062663909196444305562675155837874117646309921148,14485684799765646863886314223531165646600276637830043585423069529540448375014636170221542265327997,12883694522325455481658875870851652634294768096847443204742753760686489752532769810839588596879742,13684689660796586053312107198792473054914673102235710611421665365212278802839538483457546170929535,4605885059000353320406735301119275272323881692948488640729001789219644074539486218319571073806468776850887040,4679299418448637729042809566610033659780531093236828270819597312593492280106762040675707623126488225359073665,215853524204576713798736237897724381745686212789601391530236260640589254014589406714270082,334986226591490000208748882253810766211,40242836246227191659959081829175685,30506655569610208934367595385622920,184168743150449764029975468500158152892448000119180,145237971341,147386044816,146312434065,30507200271690417942902501638148499,186107578935543724132006104037534732693,11182284813075556605964545660575170697285347266140484145559,56226414581983599497632,227315349923168087008782106565758620066,291121621600902208966333579933303640486,1644372681581184756166685124323950216024490,338973910638288843731310175021873172908,265862475865004573717246924568182395309,196739374185465904240951760203689398703,24826828186438632118836909507678641,196739374185455023465907422772567740850,196739374185465904240987789000708428212,249914984615784381850354494976449843639,196739374185455022727911539234283033017,148457951674,30507200271690417996945696361288124,196739374185465904240951760208252801469,40242836246230734011422724123496895,303082807254493345407579024947864146368,18056788124946409587459319065481036661848193111929961631958245154630928150907758642926449901179330,13381498025389796025153138295157283180528406980,36997412994931793837440328041501126,303082807254484882484119864774075093447,148459786696,319035490681676628510171989515533554121,18457285694181580227908385635387827683336200209871834026323315456097594349491628746055755292479947,26612502229794678671862617197515213,18090162922382673807496741279639935913638860370091784331488667679753150334123081151520558683787726,147387617743,149533528528,24502240267035117713557344344019410,148461097427,265862476112593792714022118791179669972,149534314965,303081509170366727872543827391292903895,303082807254484881893733980223261905369,38944762012252738341072510657761755,24016036887874255726649669692133852,41459780822450720185048641448710621,2700651024622608480868969384942470551835102,45516262685145530513867681840501216,2891948832027248034652402880993,43974660955555465882030788471493090,32453905637567794908869738300445155,265862475864986437616289366491743654373,150605435366,2674006099871630507778622296551,265862476152238097264218605906458841577,11285489357459730314209831646181023540432605679,329669314667782341296265610300122206704,30505982130226771147785024806064626,41701287818554711450621881805279731,42025806372213138177405037825855988,42350324925871564904188193846432245,42999362033188418357754505887584758,43323880586846845084537661908161015,42837340469862738669863241236419064,42026044085716671852905351184978425,41701525532058245126122195164402170,41701763274584853882418668126671355,42026281828243280609201824147247612,42675318935560134062768136188400125,43486615319706200879726026239840766,18223662112127730687646430136275532920801529402739075129610357780242039066984371185896993814221311]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 257176455127662620896866033125685120408868610902866101013174875019661705369771688341429883687254825897981275006937459024482597140619025956838762977972640215200386750063870873441299963499130879789304204551548078442536002776233247669956540535429409353208411025617937214582157835828096148297360540491319186081669806433376796455764507985435271899230722686468547148646329706296411910654070764550650281554750249293146780901016508952994654242231293128848281261774330244477379309485003221546874973183232261713912556159226035570226269725126620309734020693278429813209110507828638878485236854071575487675002102845525420289385647691979043324308277384972062929658743461383917854163653226825851727215122988353756510077331756685281392649459140696963521186794149534363376583481732458723830126189903105062185408765105301982388168512532966835158135030154015758981148928158436997842717113367964164630600199450956039888766219141614205909045965703950505176738605261992319147031629463533980424507743254236783173879226214798843974339066712896634229301298308337366576402229388459892793759455716306117542303453719959523693155755007357871018050341712097199598951290740757575891917086907910821629404184955445247151686920185103043855473439546555283683354154253040341386908892500441268492169085973782936507701224469634291314951547271760535107985540351422010137321918494392140969571094591887297712773842940342728989333023885848728130528943201749976819907641385629827140449555159397582740524732311497799101651013943527963883900989372419358281108688048517423960289602914083748794463343364756821296784715328429141539416704253603163255371533831265847567048683395255538505655579019522866586339428334646823007790946280344635697627210199231176089451703595577331341110245995350598498345373611326939094332744975064874888460744541449490637939862916383439529554958757417176240062094677426550179612509886461214668450525529550475272946576284730055105431956746971959229410438357795715020308202254341583836255228923625009356344671458162509707635472395966183516864327831915636221984641181085258001859163219395443729208085074245348981014106385067805399379492708731089067116318325818212353109676745554084336203575453196820925518598509503239346580752298684286808160835883871244811380332108110128241347326803023474173881803140120034619950513492937951889447017270731326616197966765028825412222752515911072891789075365793270847756431739842078532900642791933245557757354968049511986996130031745197809778180634235525526261227932680526893016475580531504395499469006033147663661350469487003906120382291809990957674233236714984913942152473748242702139542746506904018280347410786002631350099146462973300678267482534347065283719721385571470803684653728790188728083656223398929382445683130071317356771774512667441403039286614839961615894517201900215423164470908403330352674044517746221809774777006070775402649522804195605664988051603564131100881961059413704869466999104771843551946208755606727629163185771562492671023892904238768998430218926382812952846801480905334073003485166214474847294049658602928868047613670233514180063278500000291619663446368921789169227684345689649349377052097724497039771795362810167238552763806577883939068493301739215839294389440333603184546451987648159176165128349632471759889010722695829067094504375926110290913702358729018908030327695987511492832096517996644170369631913509078724850005034315119733271045158111527267858606315602878303635403400862526420146196258)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [18290411707001048418476372752720569802026754728567243146619973832078940086554044669444558170886660,18423910896746105298626061609356166809189423761214533944741663932567828819415334703820993301320199,45434994447018386152554990564086282,138791064075,138790015500,138790801933,138792374798,138792636943,41944676733798531495709248820711952,41944914447302065171209562179834385,41945152189828673927506035142103570,139863691796,139864478229,139864740374,139864936983,139865985560,139866051097,139866837530,42269195287456958222492404841288219,42269433000960491897992718200410652,42269670743487100654289191162679837,145236660766,145238495775,145239020064,145237840417,145239806498,18056788124947198878214417253608275039492083921434484249907016156223384804046787109285796692628003,43893531317140859200334999466349092,146313744933,18190287314691466467609007922116633669010862144577252430079935255119816883769048677302885031612966,18190287314692255758364106110243872046654752954081775048028706256712273536908077143662231823061543,44218049870799285927118155486925352,44218148851594272756155803854836265,140938351146,140937826859,140937761324,140938744365,42593713841115384949275560861864495,42594189297145527381072347183256112,142012092977,142012289586,142012224052,142013141557,42918707850803954107855503203832375,143085244986,143086883387,143086948924,143087079997,143087211070,143087276607,43242750948432238402841872903017024,144159052353,144159576642,144159707715,144159773252,144159969861,43567269502090665129625028923593286,147386569287,147385324104,147387093577,44542568424457712653901311507501643,148457886284,148459917901,149531693646,18590784883926637108058074492023424690498869242519124824445005556586483082352918780432190422913616,18724284073671693988207763348659021697661538275166415622566695657075371815214208814808625553347154,41864200768830801872999792976761428,42269848960903835281478738002481749,42918886068220688735045050043634262,43243404621879115461828206064210519,167493437809288859307717168816780907096,43243424431337890851080237217976921,42188679704785031652210304428806746,42513198258443458378993460449383003,10385237520852339916978208663147100,10385257331520041161886863639712349,95714800934034795188991086548042125918,148883921072444186920596501391635124831,42595318310551499359806877611463264,42189689927937241304551167257416289,43487764142570948211683791339721314,42919856673668701439813268303712867,45191407408165212963735842744898148,44786095939414070378605580794204773,170156843362579415745898321648043168358,170156843362579415745898348038470373991,215853524204576716228312733039765924764459244945604818276035222559696033228744885998719593,1654198055548252726995958186450370525752353850241462727527978081580268881244609115492876554858,1768272070283892439439247341739644243969760331766362742361214542180230514528153829372745749099,30506655569610208934435771281085036,16876707997218406375844691342529133,30506655569610208934367595385098862,22554574302002168114535991966012015,3327718239459457799429711991408,4991683760158820860556136419953,4991683760158820886948710453874,4991683760158820886948711502451,4991683760158784831759117455988,4991683760158820886944415486581,4991675297235325671585865273974,4734189810298395324043813130871,3763492480381300689683561190009,40891863459698680045194428683129466,3704068939906147500674023887483,3466384448821147227396076671613,3783299521305050712456902414974,5051104882929962842485103202943,40891804018024022215632043527377536,2990996125904086208419263091329,2990996125904086208418188563074,285803329859300269122347231743537779331,4892646137688395506226247963268,3387146613719590219267166638725,3387146614605033934805225116294,3387146614605051960198850876039,3387117599499919468166973690504,264533085590115235525574396691014423177,3367337155239348876812875338378,3367308141019678125712682390155,3367337155829698736964179202700,3367337155829698736967937299085,2891948832027175977058364953230,2911758290802637286683556647567,2753282622960706511864854680208,3367337155829698736967938871953,3030615042274309120559030014610,3387146614605051960202073674387,198068764460375793728817864608751653524,3565412400770423373424913289877,3605016810178294777413279027862,3307908780684086572791647113879,3307908778618033211142551573144,3307908780684068547398021354137,3307908780684086572792720855706,304412197529351250052039954364388151963,3208861485626584720714412200604,3882421773158037992859834127005,2654235326722504952678078091935,2911758290802529200292499755680,4833217761362263787724288037537,219339008541363719832000028015075627682,3723878398533908730527935632035,3723878398533908756916214698660,3723878398533908756920509665957,4674761433972263605541853205158,3723878398533872701730916668073,5031297842006212819711761978026,4952064842608042356492755145387,2990996125904086208419262304940,266530903441214914171051680776065847981,319035409274727554664651217958094246574,186104251976636278052704415003095798447,319035409274728764623614601508596748977,200729086443508504259230918422594785970,3723878398533854687332407186099,30506001937267399695828636403503796,24016036887874255690620872673104565,36835133912271025301533785090888375,980098297141749326438766689776813367661240,249914984615789220062894583661262017209,38944762012252295511121753501864634,27747237664542397488160250478138043,32453885830527166342785339377586876,1633483645677465335101701434026762185347773,1436881192167671346992990688232281195109076154347426494,44708762003971275015698728839863229063514818890890004015166338867045690732622008679660695239708692115509164956931903608853188,32291636424574613711617968346075845,199398154735203475227950520507151291078,199398154735203475227950520508493468359,3367343200458742729527102575306,30506011840787713996911622384947917,186104252313355968737949532009231717072,196739374185455023465907422772568724177,18290411707001048418476373304900724048094380099639545358484077448771917802840571814236319532978899,2482843722555667435134981601133584575632084,27747534802792970719015794819928790,346274035325044440280446625911520170712,102823138009,2436540451517046901664355390173,16876708003264511321536722106847968,339724980652056590427460323,37731428802841881376946224350009159879247731454086474734477337163956619751083044414697846746953907782386228663012,3836087548218650282393803440915119821295817446,41378651200962255605637966211027687,329669071140206929202052464347744572137,18824324472458768444223765541556972,329669233399483758415451884722773824237,13630809339458528983141885960884976,30506011845625926320801134388351729,5620435763430931010193567583939150291674403571,55639722121949175288569,41472622673340239647483,38133455720958694374519808792924924,5051103672675887547364136162045,199398154735197429860928588432487322367,2057531178862414265882827069795002880540039083205467038012978654352677867485958886259587289859,2024938603241062488502531938780452829963215588906812058002800407163007766689745498960652931845,36835133924360283479665662222242566,3861239223657521033184819418832959308037897497782896186467863369291826094728647433,16815698448429446380224534760488753492738020112,15659525655501925509137795014300436,16815698448429446380224534760488786478623724314,291386395800548196677456669,291121621571191648023484453335724659486,2384862338085310498431545312548874018820895,2941483366530176263968804377381,40891873363221060489675871935501094,40891873370475058129221416012976935,14118562027467231623043497794730924950549456648834883087368387190208710531499702628821613553390376,34238985495088146722386423364817705,562241828090756498197292120395563971585339546926884350544706497486423792428362947723739454741953745785645,41378651200962698327495735240266542,4605885060367418443008843245626050445633658549297231814810543190911130164774374228897587086804638407884018482,2052698894058695823760063298294706249765683,32291804823107943934244923040174900,7224068506856297269,68633035651533365527498114684726422370574137730563450017004874175627418648864796801899765065235043127,3971621163802630309371117048634,36835133924361464179372770690437947,168832401381554651715684046042964955965,40891873363220617767842298336121663,24016036887874255834744861137048387,167497332467755364138630339294851765061,142242000547817781380734565951855661895,30912175072736603231053363565302602,14604998903112259715620237341889356,1611696933888469919870675388316972138894157,1861975725134303601601056283707702577079098117413537157951909171214657262708678562465981141839,694490972321476225367011837365143366586048738488750930,22635822791122141252111465596425043,3836087548219055970208420950206956899867398996,26566338151190611399510,264537061606031335744268153004509729625,204715715834678618530095582416776860506,199398154259819992294605306656153015131,148883677931164104082611294525760213852,41216391921714895509150751201825629,2073827466673090154572974635302277905828450830354794528018067777947512917884065579909054468959,37191879002803437998956,30587577290922746492262432213406573,307093723763662277548086126,354244615838900884223001227105633670000,217629080951426410447901553,167500901706355972364752476481194300274,346269247864191388985578384743951602548,12332576616512441276819301631890295,2532113324055598630829616905271221515091794329304294757893636059009079144387842428972907259342615854796726911230888383352,40242836246230734011422724123431801,291120890849837896859928585356377985914,12677689149414903410617085154003749352635730889955004748667,2853010448317195894807053773247084847502204,44420084001860984345472,308312834365859947315860353,217632032502535798014743426,119644637841643720801884393238174110596,35537307324328882912408855878767493,4460508412449091100293974130459481088507089799,299346595179143709716464998166712904700255192815342472,20121873694116767672762243749450634,32535451273410120687019319627944847,18056804426209638307817135592454278274997398573636406005644935065730885635334748266561187839742865,1611746116298028105660405314172467730977682,196741565438495168950199081530099504019,44715231907040337171351,55635704398676391728027,16815589526833631979081236127545110438210540446,36601366995458328400801,30505982130226771093697846395573154,29202602088426931691704397833618690944862056511175583868579232732114576315241562903460,2177955374092244187550528059554800274510759,13317566888996890342145364654917342907573442452951138298638246587275378134331962422563002770789288,167496683272188095479549585862881055657,1677074349220045192586300916775596709417898,204715715834702797636837746145349112747,16815698448433340652427142258928121605387293612,319035247015451934377179498607323124653,30506011848043777960028201499235246,164838389539899928650383821837029544881,24340595100350540825506837190480818,21743495796511498496151558281073587,348265037206907844846912664000298030005,18423919049864639390284434874392456460514943567748944772466226118298996931171914376778284070867895,150928811606085998838742388852581102294812985224402101658254561772850564313114074426153423147236856761,18056804427204892035111484774280858477142287600813743129340105778736306526234909306109270149305275,2613538739339776394350457057030856751715261,562241828357754877687405880694941463946720696789066988972018180075643806560596340453734613602016889934783,18590784883927851453983221585274476949533289532535696498577801686361241801577589797677153424774081,41378641286560870842098582277297090,217629079582164985074947011,3763624253738522689211404784580,218009618266481635195227166917913646021,334986226591500880541125431511255585734,319035247015451933934385583244255957959,338973910638286424698899137072767669192,348278099692785807195385091746758464458,380176407275923842260080016913644009504578146004177870,2485967374648880936816183350226,30506011845625926573002721305826259,319035490404372015228848794768568751060,30830530399283615123786943664919509,30992789678531418158304720286847958,30992789678531418158289324976575447,319035490404372015081094682800634729432,319035490681676629395615705053592032217,30830530399284353119650688324735962,252563705030937420756178438757539025883,40891873363218994148061856455693277,24989711368122979023220606944547807,30506011840787713942842038577435616,30830530399284353119650682955797474,291121621600898582188874762438353556451,227305614386365374835544676479433085924,291120890849837897745372305292482319333,24826887607559927467199165157151719,2482857681396932593296603055000183994848232,329669071140206928759258548984677405673,227307967393471033211458754418721002475,1377623212093587274734824310552250469323756,204715715834702797636837746147764376557,7553036037768321999805704986837635766402400680425246036975,1625679551879569921788199946812639231497633292730139620019072115289307543047922401606308991984,329669071140206931710809658372243592177,49620220220451736307298600406497007549418308616719792761213951]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 97846360382709889135825458874614545480002057153997976210848145310821179339754546150586344468003221477084872943179011717355663985436429836138705774123192774209753430014514114566893605145946380463031148020969821853146964480878748757375804204083263904511487778193965419426983784840126126038477195334871454968630923140885688455344699086957216015065613791751523238732246802848998962251995981932331081699849765683736960226832601157823931014204250586830339254006271794000713898079830526667153917368315582026630375089650393609260824714776912148436585959380463793149358750556187039817708223033332536625918248529796721429358808440482549783840291576426635263023494320087566935778661360567490672449709194307409577011654026335770560816816737669961159136666970046727101325863598005890331877341624008381654854385200840266692396747127965143520029960239594181064385985346791230116013540137401643906262104836119560216371113439457681277025403543143063393939849938355185755800103582606481675539230046661378698285936760730495780343171871091590129805657575515730833995137419005577439509071930851653432144566667585695710628891727899261678835443328488752926339014584344352390786742589333531029943390205630052207458158087420476006933789407972285626555330943317132244578855055893906155070829775606785810150086437253001462183868998517214852654963872585346807235377761224531265452314303059618937904862538665965837468747561213210730627775697527586203547862999813996326134644496903988838995823254463047586799911012691015311712213974634611608651588192515902020070715963467951852450395931983334949805435759438854001875029794763043634808416725614144111789793963475434816936262413986010011128381359490716178758729547396906731055858085939900643862144698250517370203616090700478568050913553624101371468464190889944422200867279559586718484577970231201555765094343030028805520207357382545000566656210464195306321495758369702186536460899098552717867381528228980639972376429686728974173597253748106733627771693035692227026879603420142325508806827541903758616442800221489276695869362627865842461986040175301361459468647301007639401323915447172275492251692462520148798804089342641761015304587140528571441466015709110638164657439507217632043869472903052307799533792014864699132446595483668023808645464863265923220407489199528635737848363384290880344150523190209477196435987706198000795739520759610656558388699977705366963003519653261096494306027493683618736414679280852102079479954398709853423032903298521783749042430523948844362076742664355075775803088103338855415928994290764617040684137309464293461607743297373111919828600708909113061755576253155035399018892875305113471393139485760748433957851876519103049241144633654732766619838878345495720032831307745355049285563105570185489605305750514649819115722279712099544526883759190510594175663759422900129541831961386956337658830095689379336823747048353867448004671139352792192052212068650521274495334766172581003388503101299276841546692083945199253411261344035842188738716184931736769456081732342153941808121505267738275123517138763144069830406020635589675386155110423927203015889910153508151918624162570260527661973391048894117256221075332591228468286520270723437368699542075903249047347487973323432712729940149480888450035568451561579059893747436979303120892080934049164341937381801726109099487689193923434544716751871113279781361894050073918410696999753814746506344127987007484055945774061103611234826068053456400226878871650648427552519118608971580951725492921029848656557247489960662992597371250060732896976643573179400766151716642373644507831700977490395282825147335320364711812247881964913678458775640117568632082231307123406872301715693020022241141082712393719116892867302922772430436178832107481075463074836286183891229340922110553328204801832028597999481067032101573108899504953824969590070711644068875217453127054876207747159666948557497933635002355504824912568119608877770318295411289683495512348315548932382243243817409333413197046951551476495831837656853191288857000050734696068461806914617631849125983775646317200265820845743415048202547770044274487163404185088961828999121806532664551857559516404947065323866407633087121510638701735166660023360538112429108232815710094107300524057077520223421197943326202)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [303082807175253092602046849529982227458,40891873363220765341790485939491846,353595011656118440685056017081438376968,329669314529118549048597859022709199883,1377623212093557549664262436495120904492045,2613538739664294948008883855871606810219534,111667484381016654225533169952310957073,329669314529129430118718006656287380498,319035490404374433523083748017005663251,38944752108731390824156412240729108,329669314647975301553089130066223830038,922003661706199399051208760126746018283434567329715224,4991682551232749009157282829337,40891804034951787901631410703733787,2943992392770128611808206880666444929203016733,329668097535028354859142040314178966559,21824526406976074435153575544984608,348267876991845202002309771546824348705,1312265068376470086359403337108951977956390,204715715923878002532761015536757380141,30506011840789780032247877854729265,18423927198008544728228779948202170044694738413416455700479582842075329650703295861096384448435251,6154876281482291610777537947851024582776945037676667802677,4605887305034509472163566035858048062249432967174015478018205775071938293673747210327510007118838818371277879,291120890849837898482719613321364575290,41216362200273177183299364752069691,30506011840789780032221487159350332,492562808865311923600667248047447167887787145993797952270662418379133849331725704132305519449600008351534364676854846,40891843652658051551169823358325824,204715715527663444158223212092111230017,14519059596703191554247662552764954349681354556281278099682228493267833383222601198310265736139844,309095864752880692239943469875275462697040044737127758761490701302531707323748766556775220964069088369793262984631383,2661936219285576119546217846345207489219968138479073720987104444776550975775373578130438241142869281616339227078785815733742325994642,12359480849659569071463988333881177217119441423316944950465,319035409512424132498784145951800956286,102052336142539954041908563716643762164408726757334972428719488,5387822153402547616185897653633,13381427246661046599890727343909485176045311386,2532113324055598630829616905271221515091794333827754581477422045950835702113429293622627847642964909205758737888787830233,68633035741165435041592805894504774657389309396719534183206346392285294418317258658851858142902457847,329669233399483758267625693162247820792,40242836246230734011422724123497977,265865153628345960063431576791345010170,265865153628366514163547994210236143101,32453915510862602247805089448629759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 234965403127306233082237444792984535298613687895578973679531747696491680328054257042842672432239643553183828738888691334603691422198148428095883183791500330432013581666736495477581708953948289868646606438469451574027390708125403870240004488724986075740798008488104261863827984156681360992221430802528146554908634208012157344272692293747171811011614297721928715616436276284853519611603786491835657719519377751114237201742003773160707178005455820097536925335309445241562091203897704250901966167970427732168889222869182037133572915674062354309070419561264830955230980825796262083726338571384084390803197808682463434924278993962348805388475441205346508848893272626861104843439832915726094574817569716634518824801301094653509109368461061899952716255270989734831246972709607115177077763814109057876512155433511199710752493412501622801014452038171906480315200216137936562034805548268191492997947921444749737316674287174154051291532615242976106236465942818763020456794965647848655128736740693330874538798438824567288150649139497593685153939747962569191328291712044329146811640844724586018771141855049499190447017793779487130504373316232943271978028856667835872296497632131567921717470654645958403595954300477353676628429293958232995229788238632045545182139801904835186640421024907721584364717186594930215436080029604884194129174289113754759479467824649686492218000540675376417658232721841738552607693133658890348128780192499859088140671305590682364478028423905929457929019487872039963285272052013287435784187487479620952659513948919834770298912674427157822390904162550902787661936643674094427486570793097989594029098259962572729898834253728810756652760784897603267169323410293360051893562138546719089428982931871110831974940183001675411381107497065312015176931397741080149673699495121210047539582476015847422795045107870328912646006567698367521727067230538857578375402231074986670637209651875671795874196652663270402233670400663166820031186757633719174795922571631973320561781769011500734064296425418273314009916018777671646657252662052729983101241480311412741912115359175803240633240672686275820546995834143391555023366888250534985344032776463967253717170988146880818789177566557661150571460628615354009456972364372301791886293905852946974689844403777112839684662122277962855206449195706889878151853703358342867817131402749596613666345511698461547629158860011092671275285264386960523259124151132635426880197894680715981452262390141465957315282116549868012818848591644978544704204443441261979794110615932704834176314608953406235328675263338325569717442850929225723766857442199820581088066933362979633826678980517737093507497028042999776664619996559605156603903409271196662685656417408376392108019018530716122597783744275852574835427209572081348049534350424639957493677130422027773090302506890383520915786102196209275500026619883134285737272560534702444437793039032910893587915500852356529819908839452290161199634853108754627560889934929963336925388337066210463017680835282439162201058633808178557754584)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30659603757596228494893994263736330124843861640464688509518092039418754529145469277697,40242836246230733434821234062300674,38944762012252738395109109116442116,5422347146567456261,265863855316467392913848112689118090760,319035490404372015081022607610384225807,30506011840787713942824443169248789,14605058330278774511948778470381078,186104251986539797038443574929431729691,8378056120748523067903236125857243093352167350097745670058649853160189006904651810241781520930336,170160738060645488230043681693063648804,2853011780385303424781479387309118018885162,1197407569992621785689112292567490223501408153194993196,319035490642062546810263893361898296877,30505982130226771093715440998553134,30505982130226771093715440998061615,4660951429520483492620684481934226570577838184726904291052823643098255792330175527623407473766612268910908977,4549711394572603867728902718383357571207632435,37731410430213846913947700507214617017700900331648877268044883614948889490057264429194581634998306751340333241909,252563705030931376126954260425126843958,20643139726877927581356878980740407409751187126920221878421430474674571554509163697736,40891804034950016725919360499095113,30506011848043778176200975827375693,24989711416489013981043327020701262,204715715884220399208252957141313918543,4679299418448938008499668637797887856042911779894849240867695895014384212349288752014009213107071825161492048,43243602716466869210217939583899217,291121621571191648023484479724003726932,41378651200962255659681165497800277,30505982130228837183121280275846743,319035490642062547843209503895595259480,93515916624097415070418240317215719964390717571942574437334022917821681488718435692674451482586748536,41216362200273177273371357299480201,9220510948983017154660799483810502858573560362371637876415,38944762012252443229196128323901132,40891873370475058345429382498850511,8378056120747733769725684313321006406466321301399389844798049293611075457154327564392345744021244,30830530399283615249887734573471485,329669071140206928759114396404884707072,329669071140206928759114396404884707075,30506011840789780320482652052035333,2582558973801189597466053601242469740732728703591222692828894577210453836147360696794018628238380104005381042113809061641,249905167909729171452120005061897885450,369545018587740310148280724233217185548,186104252313355968738111676993543247629,4605885062828776419882083291537651945617684559860819271952397038944059186735321649958881640231904261546546977,921994162525817190440759806284696126513418239285139319,27747594209408632025608978745202567,562241828357754877687405880694941463946720696789066988972018180091977360172801386699976594758741764085640,4605885062828776428030227196875596290691467313498331916158270613607755179978821361757567522458555422244706197,210377886352132795009374102,37731538890773534221482044733076590301953579502716622497065285494143289311124737627257853675730829157423321814936,5458375943586420633,6791441433288087450,26349307152972821695286580802214524612871687150249497169980277010574272744380976076699,1768272070283892459342337909071635683955204663266166082169368640485834096329447970533825583007,2060145019191591904061881325472,2060145019929749903983484868513,2297891170954439494140212549538,1663917155695621200561049802659,359067793765890657222760356,4991675295168948024369145943974,34888101789465364883099027312449447,21905457970150020451226353882208168,23690844888787910067430565584410537,23853123972658047252902510973786026,22554891247294107817265478655645611,198068764460375793728817864613315057582,304412197618497440433306697062836148143,26286993318058866233089087030532016,21743495796512383939867094728939441,23853123972658047144816119916894130,219339008541363719832000028019639031731,5051103673118555361937637218228,3773458871183667386603192719285,3723874771756197643273661880246,3971612704273696372927163045815,24989711405600417246976269611571128,38944613459448024149449728915937210,30506001942105612235917321215678396,5397723248485628998554175281085,5159816296010221388152397010878,5278658539781617894542712936383,5199488416333533050810229987264,5278660957928441062175480715201,5516529224629542598112285497282,5149973232908904978650550704067,5308429557937433653837638604740,5239104915737452358443287648197,5110298694438806177156432041926,5239044458524485725745940961223,3387150244481545789673023674312,2052697564505547653836002778307406487197641,2052697564505547653836002778340392372901834,20446451717255293473953898838628299,68633035655609924096349135790474117625163518911973187322351867364960451652930773607003379622771955660,2052684268412308591196439956953730719520717,2052697564506023028860735139029302324074447,41378641290187205579067108586395600,40891804032532165248837301326059473,30506011840789780032221489575270354,204715715834702798374707509096146442196,204715715834678619120391383975094032341,3723878398533854649948206536662,20445896999212123640973902074779607,36997412981633019471709303847786456,32887667528986589827083353238847600211146114701275,7553036037768321999809028056827098056084660198075946899420,30173936534539796227164128787030450398183259930701653629205138936984028457844167153632,30902437369124444628758927002089269988174162495346205949674568590636117564796120340449,27745600419257634888514801403501051764880251381886479227640373424810398101337656530914,3030625928657217708396455761891,24826798475877689269710310049159140,27422946905149826026989548906584037,2654235326575021078678824130534,36835133924361906901230539719677927,38944692687610538143571344817657832,38944732301691795347797735627560937,329669071140214182314032084179932944362,43868905198128947791579461660182681579,490050477595868071202846282418960631699436,1520698310934886722276724148550368777266318410611955693,39665930601939259469412119700065063018172071304235649078473207258711813212204486020978027355029393607156938947000724521228270,460771810079832627041093502857336901650322994166656150652374325231,20743122785231094700143528144951397487107136885643717143399799429778164655609904430975286717116202368427913229969525682837501,291381969176551223736080382,37731520542785974066956279961713015701061367182348682870664022285513939628318734915338407837486481645450756724735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 278180090160003330928166783815586700764001253888429059945590173041380262210746630621196270078346702493726584164460462586271178384857640276608670502119993559480561426679171524409422086198593906600469950456999412312156035033642163765828446862129693675639542959419814491635183138381622888477074511633165765113774767518310516296548704276469337188583364743075728305231305369030557827479570804899419174917907608403647274146214485921876728382513170445799384944466365571603307345087477608589868516227593426033895815634995674483585138920190320372548530686332122592423630110101654081071606696747284498531965900142639289726044810594371012071182726798502604778422926014216321193570764597176745676885473788070201319185816020271651581581712437623602196208348783383062431795702195526547761155254669199169458722924643805762091626945647414456941890365856560465130934734196723931847249293859163709040624747755305334675094386918896563787576593213355218400561823340575392723349863186554501462941309828171823885300991009807293363748998988388033743984247930834981922201727429047439154354934218255350044217640709468807377034249320942624780083993176026068095902866553616508417321500417380281849632631353179266531131758266069602165442645933858060916298030451334054237098265462102077423608653335364597200775231387645955571920207584486590760549266950065529952760606915047091371404449817234944491629385214088398744249830505594090996651737953656905920465498871555028446136056117163753978902635238867792381956994579594830613120377748450732922561744788013144992212639871701112632403368498128409362508365932158244488974642867526478878587320580147652613895658374182506168062621716483043891688979310798549442363195332434923299770332963486216233158714313978225202704607972491115251739783405833770921369462289604548102844737453488851499593061456768431708674421693443046310508133379081547641336786353167970478879651299262560631455689610029841249391025970175471740052784734686878832366425005830443015218714610166706983089808770708975534171543512505802286781234456365261687901203344503199772767930121330557103257396491245884060989365326429552820194221382036767646318670890657504187469626473600189359930639729744894434118209746062819652188985631209625730230860191179328136282953088590888108469679682825577047587656090578316567172248588731040145148875080266408192559456075428156901488856573967729043027689020072304244702621378876466887088569742906016814910312042619977304404021114836200943578126858306217505621834889439852543897115359768471287625283773478502617981568604451490700279686366037927297251603423994946037546481362595756480854567327338583867052590480682684388800177785544214008260349744532909511498621083468900162015160434153774875826967114965747347455213330400470135977464347092496608740877244943697492315480153697098961879849767230807547015439833458874639909650164171010023537933823813036495742561668426444902054901559291229790705857752677519619881238228656030541617658585390907290728887266474570274379621494920183858811408473603865521235593222297229800561833217780252927038989246522383876654863691949022439997349919670424224907667269371923910330190026825057714000639173104015830275846301544549715651437063173558050205905441982092263794754337623135664995726176652801364159136997969639401183542890829137222757343239696911578611293680133530532817477245352047482848707523495931484412885729605940803650470437873951120930637751137071732904932842611800899056271484467340528654)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9345562604258427780276404655622518973221445147760328660903078380459167328763759160500326974462008,30506001942105611731507565880416337,1768272070466017667988500009470335237719909560763891723330506720603191509742470247271813879891,319035490404370806155329021205692815445,43484089617517743236688503462456181189098715846745,1524593286639964308753499125677052647446635,68633035741165435041674327144272426599109999830170294254368837889250347919116291804380440028382337149,23853123972658047252902515537188990,45600675622578395650178,4734152332860045432391905286276,30505982130228837129034101865355397,170160738040838447601477592896631085190,319032975355870601331167012330057799816,41378641290187648300924877615634569,30506011848043777960028196129511562,303082807343625028236126541080311371915,30506011848043777653779023422724237,30505982130226771129770626296584334,265865153390661472520638568408759670927,3723877189607530627757351016633,1125528726546915587335791625854661136849991957517998269,9220510948983017154660799483810504067794888196544271259839,165508845277881161367997191047443880134,1355845137446413030984783555803250922232007,32453885800301659398955601280637128,421297581372109035452750818854424090787868489334276822305210767566,204715715884220399946194777687492008151,40177668845527552643999753175555681148178407754083726765693154,348268039597815355338288729511734614243,36835223056044292726752563427383524,2177964679743216948405753035524183924676837,147921208319560987765432984413085903691597050328185644767324820773448133872649381478669962868240685286,27423036036832654574369341643528424,568963797548887143105519778389858648396268990924161344760112214454769320033679948874623296769179853003028,38944732301690909904082197569083687,69180182259983039324385426500492200038007280039003847993260738707401112356439298407054413202712533341,353584951580955029456525739244800514416,4605902983247370911775204756307277723066274487380325885598898323324967704231738088258033067551100774243211734,68633302796592874332516908215700346579327279153190431094952025423281375635767109745912894648024668633,68633302796592874332516908215700346579327279153190431094728947190569015370013370260945032593390279132,28234103142332707307260887808618520191287143917038128635636907076476378017497138801913203793822187254651636192081550768202874498622712248337843533259790001220196863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7389570545306296393168223362984145113663462370271387351024244176847615076796166902558286020866413248598922457204931776310707714580195106870699313609522945159910435092203114688792117481295335442621821695172761988128075317349419514013855408286927986105178617996125164585802666378563691834383518105049915846734767047574081218089625938472488902915671612428009368436955857957834111836977545279383009832234531769878657128495607352287250718010411637557313662751301449382464993877673329961036487782841265086296608047797483590501432022543406715745687352262091134603828784608670581266431044508864812915993520091638467092387605055558041980127033803197551048765818063735815037311032830206620998102317136376539060778924169941052277406155715452348911843774454101171579567983469305534335801703157446133562496892473496961006502440446472396812491434821072226957481332021665361769755722970488373396321251021479574466448674035828518072876108455140428725621230611409272465280337794753699694852020316648977202929982559344964968788538538873231346212456913081460008428661087203993446916887682084071961277570529993788330906550623820349926901274312234496901255373715659510652320424332878222093437403532078331966743315313865409233345673426353011611738936307931727621158797062254318106825548613738499777354308466383244808181250412692171333844585458797057239632545042362613949973195858098396307014673547630931936114365941700169240124355044299820451858236392400914391001741664851414653789550632201448641220449142329925285391878421573342412610968384710523225970592447318756141533425371557242794963800476181243579446563401485836358075647023745040570525529583512778640333992012139868881506506685477822140154678744523441610747769101761212350277312538610148828877079496228967289050831486957299945971514035337191908063794695320831878588075242572014197178562328078732966002933583102855439136825744255627336229410945993584777372925108018601065959505360037815968539857638041009787954013513697715265281754879033000400943540424361420479371448593552973241743125366480473957068491169444974349994258168342805881929783447449740783317704759592426145286337238920840247236093160962920606614313957411339184948397371629037287622415397572256457669637613545672198359632428835609757867068915117915697165380469251891099670272822808035721482506342441964793982009868368980151375749093733156699218280793453444837366146999479412219733230036409116172400489440038841131096816149639611219598233817232096187229791933245590744306478174523941283720311005860305484602183619223068451783845546984778138884023067670406014619286117193764918023494125661569843980282669975534075292296944895452114185573909676462995474294236031315651421603931632926637920045216145267388252162294185871625825558177694679994176921872156559862567554066691109083217100742979860589474226886288118800696487480150511561522422986136799036083715616517250128330607017767312671517411626684838217814191327792580376570957054181711835977815947636896660439683609847069728836017212239354496607199567246)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669314667782341887047811617607129767,40242836246231619887547615263857331,348265037206904216298512341443082001077,351586159847331052477193612985072982712,27585225980556892053221552448248505,3723877189607836876930057804516,2613538072778617655087867055298523621792542,319035490681676628362598036925857143602,319035247173919140771102373584718273332,30506011845625926320801136804272964,204715715884220399946194777683734076230,356243407532905944832218536410596055880,2384860347001734430674677651759696778566473,68633035741165435041592805894504774657389309396701571231377485881216733287875290202654019074549455690,37930847710032937622348,372869224510927031456471472890807589710,24307807068381469058846105047862208944503783713333265234500432,204715715923834481203200828100095646545,250134371140221600248795678167426143787016128853640935492053736276,3026389329664077594030064710062274958899647012333878123180945429980755803750436763413914398897259685864583650669582457693,16226908237829729717828490520271712,16226957768730665740421124818312035,24502408677655787688965722352327526,339710811823014592576068457,1383067729964322290150238304213987380173675,3026383171597285222090038848610163085302833403959330540999232927246409722157231016726061087584460187815603162634812234604,22123727749190213382068843521576820494615124848,11240887863074984912197657628619219585390287731,41378651200962255659687762567568244,119642203556371027525186123998421326710,199129957238692059277636178043274022466557583609330748035258489721,41522631667882115703284710234559152807448981651864146373437158039851473790,396611798474068551750986219417274030341372973915222672745144523652,309095714189254426205753739840380659756638011527138694528945428243222708029863524251356772984689572690806857806224264,249915309540382373162649961903466257289,789917719512235413221253113381120391029733507305633873968788970379,41468604950067456088972,96427856828202430009819342711668004930180967361344805863955344,5709589710994560870799236688023364626264038290,149277618301628090367081736320905654585784835271885760161049119037934061743590506129740949326688180596825239349880404247403145851402263983354606958801590999346735110476518759583855473510685608,319035490691574103013900472982969195434,369431539501632935951314051383116138505021003628709071684925438115209566886797121889445138198631409640730127505660844,2700703529128402341945454191438290191129519,37930847710032400751537,2700699541444414987197835480017109350095794,181237399315404638158211202750792429971251141122996,1312283013928137232566794991227374256004022,1312265068376470105707086661609851316345783,91719977817954298160387153946066340369478393011129,2786595441529701806182591654997828965258719907455290391334218463867706213346155450,2700680932252473998375614826718265425271739,23487368322145455414947689300993450422612341695562387268535556496000558458190112960173001793621625996103310969085722324329272612950744001,2700731442916313825178785171386556078365634,2700667639972516149216885788647662621825987,1663799498238667196907264346608492913625013379180048065485346332472462444063094918342742335801493826496362954658384372558334882061256,201669663969697604844818041860646743447482412199339793200503685096887339580056721002260637110584592772630226255975008038898802045632871318331231223049127322601195611297513030959484162374770918714710447072126662176241753294794497023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 75708561185344285462248098013312903669511059233700676854889439034466978938204296124193910659156156295995553217397117685783863662022405285689392630690290192942487621569434921615413286379644301009421585481269440186216802813501014275570164195644579214250996438662094592186965639999184259193287169057376520409227478205845566253584011119050609468777043624281039882228185990056697694322254323828331047135470490261463413072319984506751139541175131096652178231002318236660676816971190880333544610732205167022628306090210375325917327790909936347509466633008727674907259462288958089945872009418179584105143185323850253142324192589279684652526782961206800820880419716023232506953744994594038410305739023733245775079810259190436316685538376196076070268940353455028671632570468337099241900291868628646108866135052503182776359894844775955172325731012011313103543208966421749509658547584832108710172207798998489874836552918718865085226790535724241597791865323107128461851826212646141747881992928553873517169125786912224195540595081557499876816782678027856168837787195523993611049447869722769744950766928255715119809700180180839020508685342855174279527269272873442421331205073130915984179853132535968733403026008232556679344426252941501188651967959304513370196570105311413613720354200579931115054443975611950455977347469686891778911525098264730665652915506441270387263023079476732770563994695416439807668053391736145867197541993696757040146294766138791170434846100119515043946879286711880643555267968228519216394181022112985200336356041030359875739685846949146322397315182549676583935865935265016883174694295926119463437329335572186586061224559926854185458307168767205736300419949325945299720648998394456726530263610924421619752742953943359614934365794088370252717649632286180092823977485230566558014485823331647692568237816126607125247216291196306169689030906468435387545830328724729649542181600393211233216729642006806124013556740289296067463543107771456313528533222448284935809180515047017398942623215158371825462418304599182955734151420536977532359886235138932220531868803069785569781018113615839034450944141976943805027230527984690141597456783770200247380912809564212009833841581702133073236079008105818084448486616843939357496109758552663699851095362187361307187160011767570890946703462810204581558585389386518730343580600271551955150237515051821233519424816765662014162641638058180374425895461399074344820555083608283852769849948879897973179417516604306631645294661654228759467331008275030136593132447134737982657741259540670245648376171013701844881042077181040422524783264839303923592881403697699643483983151641079907684837012842466767211286338864755565834270638163858019526137087923892051778952607477477901691092364208506533375981546391233678320266956263542936105949591494082218067956304715279311234722452652468504775311948397609963953977378977920411021924048156103233737036640784924076162203085358563246479175889856169976144130036241614463659248244575344071228402293134537280297416461827625288469645)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [249905005630645305594903428385948310550,751327671079381300143742187551607743700505094623697943,12776008300748285719172212175508065496342262917172655365221,199398154735197429860928601628237471039,101481378050664178655976190790501503575099855420611157898367509567611330960241810069134895572844945335510435274964425119832472740937226779028673571953986,1392043343244382170218649675917029444547060328515617913002277852958162765712035367737169655915470721359422427837435142169594549083551,3390072630955271054166836839292845527065009569,27098517496472559311170319352798627,1312283013928137232566794991227374256004517,1312265068376470105707086661609851316346278,93418447403892561246673103870818804496786637387532616675046529360236124146132067924154422089862975578108275617156812150275881042140654050772,11770763109538004475428670007440092314862506571931815779801,2814902813908429049165974065099229397884386,2700734102589339135555670490659352651177453,51357334584680275667473660150781155079106092117679164400107103041983296788353310701008791496025951817602791631979770198752856275060050571930926229593597,3723874771756449844852794629630,340166981314028900344922739934782268922826425646034790446880471550824695307775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 764824302817523428402563654151285751495511100924161780671966444124834114580982590691874933801135393848176320945939871808001342612473313839111526400361666995478621584457517914443683438000935377769513341201421737564710473810610349314801937162481834439802970251313995711804532792925877758411904054428575986198469141246177671000396230507381776315774858775215433074539508346400001344220123385056940842608857778430274635285698823360024601639567362320072581171959408487142263688884047426295263264576400877493639911993453682972589624380228039814302648648191756569285243074186881154073831711298021385128717311487304061333143765512929209598399175457921460265691053977805309072604400152521285740402973239456661423888748857894874969721455335978493948081251827473196139389820223153613973428668527567112805712909672576977286304808429241364925059380345667758680919170471659188424229203298991349871226644070100627380828198935818337048390199593611461392529902489198711009519701766259740371360679428265957066541340918472221509913344599123340798861265593560089250666866446560031170304975965579474969303507839491453941000471626074464610327517229124921684974937102180660327388172642380246680839267531960530817857864276340512339377126296060494147199044034063060686669003230158786327361337070181314877336023970505538199136025605124692484641845554602926946122882729433568903454431619901750968283104183204691135952749238631019234792731295685207886767851496887890192937014285082070861168492811233667055693961565910061861605186105306792532454172962380826238245269286814029042423449801843755485264330648672626462889096139875649011119166316740073771838056979250902446307889918502907651979511791410659074634735292464105561943256130393127938785575309871278302551697012314692842563079680709143311599782566436700971247334909253091162613580664750473368154885138848713649024356072582606353011729398556554586015904009941880963517851477504849302757488335428286638084466195478158752669987459473849770938353804195704813657552553973363667048817393479985321851381897245115895618971779378899696742276595819184983130911149735944847676613346755373086358605166876850908493802592079309405354717248285783340814721155590237236590074987029796019753108180552315728627105112531349873887929166756532690918609819954226028736882702069887030849099935095416392063010526479886094611257447461535241705217269981869262160078088958431194102131233738531190289566483378609159188848409161507612822576069525082345550436511379860726364182129673216688832346257779677442184604212327624931955490921235951394621157378343973951699380623103792299152972045488099842284251877221093215724451396798311301136251272015390574319118405242471490478147120972436506401863896844063896051748438772492388750700256566244057987831364770887883126742392238137171806065228725714487873070891917784056267276559187658695472274052501010089797871526697022093543612)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3026383171597285222090038848610163085302833403959330540999232927246409722157231016726061087584460190029320537871015321211,1513660381019859336289918784786454227820196,30992779767755925229732102632578813,319035490404372014933574755810274189136,138255371325052250088146331120909688658,37043332186932875992916,751327671079381300143742187551609514912241527158021973,22123651519957847875628673539332197782985383766,383165542741449534703494916543023989431546056927092568,96426042353473640226272527959391495109624083894238692582104921,37731410423488597046944448136419076258475096140653918555175024455357678985014864434257715978841137886236571180890,26612502229795121375705987180404590,1785934792839017548265745150998246533996399,2783027041501647588781717528482,303473439558738934466879416,291386395728490602639400890,1484780446785067220994414828219895286420228250608345036,20743062246507140550295258699611268111274545319611101046238509609671725214746891509416834823858109907904468679164622249500621,20743062246507140550295258699611268111274545319611101046292432795823265204595659471285490532911171584882888050003398042427371,562241828658164726731974287034466531143312979790831460219676811233623345331642533344892637881517101031406,1484780446785067220994414828219895286420228250608345075,169927165923386495388018759267215508367563562056672563184464245529535179097517080650675240927493733421305489372877834458157391871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 57018423191314583941064031611672374651944134392225653885291870433067152157742732279665506493127363804293429055344465292654863817737323322817493658441566371045280183234471161225930731867577679118697860647152043831036046385565691987970057244178822273767021556356681622887842613502411663243659956088151205464196786425346898564145465638968179686683883681494263811688022047103597010932316979741177880126213751485311798473923122116021705977460713632897367828914055304464690901042908019212868391634906054326756279419293263417225089394418526086709219217384381911836054243317844398001631807148577646048246178241684474388229364121226639609111717661047458404154214918950882617794192379505185797543250175599589887463223781827760530041722783148806736162641286793273394008148434246279855294650231134877700632743949328208629534677563331345433384834865378795462043256029354152580886733748431431189875102542834496367172458178977924199277020962589487676622108900038640587382359320457440149437992941002732656715270388134326277232594817815507617472027682806620442064241643262883887641720263242569263617586903215632958250593475002392572390317594766220201203025833865590172761185860826929792842595537380988478628447271287609273866915165921852926735663634482528602311048946088582997148389561743311050378441487907240988011313472591242621930394343100642846007547757868841524019073015713053497785120426038311532266401408925714424717172860942076921413577058147179665709443662597475312816395985927611268911344204353408067593452316546120468009349049585871082941155522099992562264165561737893295304938344780494846327107820201649715891136165034464418354345219455663344024167246757674294974322464696119230446486354839281943925793702520651166054253995188757545559310481887441237099752694386475701479087282616831475729545239334148082731602071143127376636945417808321999918050487272794498155872500769264636139527834662772449071538517846896452846479792353952037822865974348190373046082943515705671586407379006902529312370794693030762596769521946906252974116761869719754508355427065110017308867923569016620159098191668099210416869160354216462106824338532409949652786488642573179765160958615827599902339339609990387953640592332458657981013973389545796762861775776506086486284943515682862704168645351280420897400321705844179710282192081865998518484816122973590313012965374206933733141158148240828064249719180793226865763927060569774765820668471694540619337836271742516814142138590338194413680256576443194344889725699427846123759029247667207661188281427802952038336909926927763594710717520755160616567249719416785906549941786265743486023762381128524838619310453818344055844355460669830136927069323947167481880599402825654024529763514796834483699624106165944723339052036154663196510872005660191147996063953496845110743564343905027725900377613136095586536280520638055525999455515237793242631541858128960740501548080880314119749348892188)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [319035247015450725451359883978148421636,1236470341237239116237336580052301546322103733085949313589669000093506003809845289557019942762337201037319,92450728745524731138657881690561179820553283182612,889040219637306297616824864785008500171589882520641641,1377612576890417142359527563342537069043818,1633469684808157361949505861260407424295143,4435187702046283418693158043183792350142555662788987175758188081422573,8438462911337139104350621743030512,17127529484558481740738660873037023870152221621523447048985910443787643638013192795779890916091476842442583814399373276127860692313284944,3446532382045805103250999082640992029966639960256320850794828434368908464694962946258000294648434801981839346869840126087290952274857698217311619737186608456022,1524566034626523276987775875600604987662755,9220331327872332491474743500067796186365884900821419958696,1484780446785067220994414828219895286420228250608345561,41378641286560870842080990091747805,37731410423488597280620995115189122063883669979279331612339791917605407824788729175301041002709298285819516264930,3390088985777017979516625629686627580801819107,22123651519956306293636000206523788764974096869,26855039444711831132089280185311718,1236408824743846846036326112042607652654905681293931519280474457529468128879224050870672942070578683584999,20365906453038414108337420548874728,119644150667697816297870712448964895211,30508002606742675961034522754327022,20446788380120857423046718361215476,27941518255663109880749555378915217369444083963986764487812814542756651511,37322139552742917549580387076153848,43242939162468973256917989867037177,1682412520169760777466297363884065855480315,1604468656207568808488523078358324660762511776003727870,22123651519957929094413280593712289293116580351]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 587726173512749268705243880617502894717681377488116080052406786306821156999536128396553268537015083480370972361229406179849606407991802378596060689668117190812308605376345493083787222953686253809174654797657319442710643401340549168075070377836946862682225695815774164983468665383523687589179171782198686339505138799357401961084741452613008558368861952514546655969808520716984432249153728076093292389201654934035215276443309086015313463009077253858343218799487338698463858208020806055987549103574393226153782367655919196364936260426746968719333344864766837743293208368005935614003950995057147627343314512842133635608306869703022910611325591333597548714738075654295257595730455862799463054709772988195024741329247225757024994140165257799094415953324483761523165168519154905255998522421368978637350438299666293051549988178020421067140071901404147936082874663246313905366465106079137391677753441094611195369786122402808136886464864462220529286186469975971563288305410781029305731679775959652694767261437136610275697073637045874379045715598116148708102359230298872587824143305975234486425540298216839312963157379818118646527935485239277664103815621269209305553914854687731611778153327952099332436684487854439062364236320307674158069747301450219522333584350454548059644337789124917109700508409901522360157841028597195688298515294939709543178425866669457402996771183373681406243703061096805253668294453495219532169445148412113256360599847868305049211692915265897659073016340222337761061377389294039459268173486048869894640022613491467868525809513014039063235865412995886813890747431031790846421403442147640403302857285132578201396993574694666995375288247411536288176896635713148313023432630005431945230102398379996198679985837163263968944418083952085440043645577109615149407763515756234374975325766127743999220948875889818339029927159710917085130200400239044356430562779564008537005831512031087752075321292564930607475848938709459606449512527583364798087901822102641256810976101061249167181551625868604043625934370993417988338565291376097677959622390999132099049910903706985813588422830759035467866001776644901527170813063052439431379844923101177339822198211622103624715807597929132518728284481760036408670449092521074758642007703810663258146111513929875390859386302313933994698573697008091546790308359158681611773644045058818235373960545455596001892388286989151916203712220559851331279023702643866344468937225200897208073626308878562451410792412688855978979120647551985383879763851334612906866457585637675892942919097006231746596789752535526856136108863283630971369800324194836192237008840903934369635442188606812474632170164219763415218937828796179751267189856000515010973350414820580761443453125990764434982925497569785223732969720403305084930741737014716118520927106995752662151336302652777959563005064161424420827208382566122298836064461993422897681384985473792088722677431881167058634644)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1312283015550938009848067245114679184007680,199398154735254251145392007460687061505,1312283015469719225241012865023169052811778,80356661767205337177484018213261928482985783280803992182465029,68633035761545741998263043330815296588251520344625220329421221502306396722899500861969178682146169365,2661936219285555933405316963952046307150457862125290752234931307956080944011001793936133546064842648516861791610574155966307803603494,266529767695598123919132492766916387370,38032207385338650346967903227955389582903504686379305525063096753410264193114290647039622351086020992686153540145,3347538578714851589891679167026,329669233399487385192874699813278982707,346278497385772159584646835894950732367,4605885061461010381707085954152719269833385759357167792352824232664493908740295758603654215255267530586038869,612034560663550937059573629634447407281142780318867054910373668862576787402039349782325304612040714098384713141461592,3733778287938067680007212081765,32536709032571321818201923099075175,204715715884220399946068659303323673192,598692458358539908584387942368799353050900589327852439,13630809339458529109255876914553754,751327671079381300143742187551607743700505094623699867,319035490404372013900286766138627433382,204715715884220399946122720092111414183,4763885865754938757151812821929,581529036347038422503891882,43568279745794466123430011376772011,369431539501621731212162945386982798498881030756754219723789178246188150085373437330993263505914895689823469900506031,1959753451998358940074321556917082166036106842972434285474479240114913657302953583581491372976,562241828791627243860728265887783113993333222577779298470592557807820377598064440144447811236928742859697,43830076421878430409651,27422996440886613064122876165202868,1312283014171645010607306083991334534521781,2049161653455902027895932178998354271370989974288733273569842117583801,329669233399483758415199645759977300925,309095714281007810134429239457866403008085754638411144480858465250064315615189889513704668059403261712129897495897024,46773137541680851404235218095199780574912060597185,40988002177086803150999370342361443310934532582287433459743812499962491852716879251236209849141364999172024195264533493818309,296512277786755223725263208366019238942292625659997495764099790598161927152449774637725608931896847449170248886876882190438245319,2990996126347006224572701942729,23070623496583703072675683949864949706299823087027781803788735681123087225484656878540,350936555664548598312626621468933170127,10129227747721364355350955862852374658148890170064596386707030619666324152635312752891613531309556281343747025,43486744063052582259766787061261267,27747594223915741879003328620471253,2384860347001764141235620428828700319622102,2384868324317345400682418509601883326981081,30830530399282434243916061309019098,30830530399281401352353120112780252,26774781336636177137299595848688605,4035074530224910518130475202037953741089567549436990350741427639617027047520566311317540431753542201769400946753681236960,204715715923834481203200828100095812579,21156323113380096679372421145976987776674209654488795658682630124731823895046595119463462001590483073956098392998835401532395,1568460177171815787977549467101376294105667460831454188,204715715834702798374779566687769109485,204715715834702798374653448307358868463,2384868324154927626423370260761256170038258,82978119972363763141910612236675766905835397210206683844987552530438076375349279586458812014549931667660181349366,91719977964977550671172290091667736164772108051449,372869223916709767970390883186785657850,37731410434693336765422000686250823034625608796796455963001353436460102533784854454116770356472008728996625884159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 494085376018530996132320929322845095297466218483951565150547897734296880469048484093495931842098596313582034764678593373561510006647233000843628811626467521476990439651271284322271635957198601272373993670834011099091995217255912729935614683140622319046294721434616231176656408456820650603890351858045523070152210391159367259054282230211578386214003384455223402518987723802162790932484832439566400919455375583867599392501682989195233867231975961636177105881660642961417899318910074798240539874558330645433271901339894404329167212203967202562025783318819384341662094204048758705437522549987995071866360495699056730395889292660844891081918786626597926773520261415757883073338478270091411373282377821734591731323304204345657548103113714738911264530911201694741240413205790917019908967838052408119955102509898380328852822152959856224590916064732458158936877746222938871029261465053746534028365308115514040004984727270546278758848675238508922105621545135021393651085031894876261801993355605641337184903916055191917095057642898731582782074766126907558838261705166483031903749613654972012114753357543465252045488861642953384902208562675996853245349252592483294406271780658538935025873212400904569090169233549529067214944819753814991477226538445956567774723274000432124305702187049381260760374908552918392706668505027902337773861715271270183530895677659216323425126581061429474665175712960493310899774750010945323287894228083537711845949859971365844479309344509974711403263917286922381851799225413333488075056844085675840536979091404046298317895813094015021762890990712485096982938068508358453621581799006336277307902047584751826919706806615105340369919616139731426513705157258186312677393651831712684067262006479286533220117323729179190972447765485641225062084821962621655200393871284654113530285806611145498159754562080891623105323067614132977989299619684133535981620912311680839852670514415543495952976968335366796927159489574632401963906378560065075745582730315068578529716478373429293647594289641587989933883379050372747867402120016837353445226477103647275619565197307672654426928882061082673745262866058105984529772075981391999450139152612532507530563335104660841654831120706267330112233712953052325588494839655729486643691644593084287322715841650489733753317720618141324638914119607921686262954530587980610346370817464879973458412735562301742747385467427568958354793899547693457221340990162395804996558178207409262482581125889418039364049967547666889970742071166529977353242108759101256686857332177820788453322356183204546667960052495076667186047788902340210712719551276868479471079952867786321733633118323759540399572370269589120413103193715050788150707827792673413936269124540145217956468200458807570157372679134720928521639005371462628202033265399126873197208889690720677246655749894134500910459127242719901217823968946198528432269226983497962160227440210938240981595492096665241632220153569159736973581248194718528601610764318151903374615786163200850639221901617523417416657752440876539063752940187611693840809306869436357908716483208345751174201025084313672143627864587432550997436)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3437802979111005735043671369344854618689213527086536526393994362758160,196739374185507006538154966090040583186,5350289552529531923,111655875960248030360233460979550184186558358271914448969634271391342950595160302238480814526809491992865141871078474974336951520950015337494,562241828791627243860728265887783113993333225189249785806993295844756999034221983624426123252306297332767,1312283015550848863655619961050123774207009,1089462195056347209331055371300,904041075297425974236687827035595090907299940160250919,319698887526994758835284775178130170922,57868016081638402383663061886330726893618753889877639979670454171697685554,204715715527669489377617095596690416696,334986226591498465050957731244659188834,2193831329389110511690898013191280312675943593593239875926508032043531592576116012,765283921132687861732746066909747646437676129650844928237488727738255373817087960238895105420144003483091138113237831754893839687479529213895985,38182514110632894630497947721522980435953002074480793704308383846844794343642783321335075783343709554254538712396,610768827454537921855899428492052335132242521227041602452053249342960826160069336217197329369718843436264678599271845,5003418235559978609256154304028780559722189365117927047245405662249671605642292725590406607688592596925013952069445461421,610769579245090014910186455696233232805003975180301521142566112473392628546273101218272484025019524903516005294679502,30670894734795394082921786241444174624836195778719224851706469945529142419853069106033173989500343371274308249742063962676234684041111644055342617489532058969965221254602532351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 842047322413813454263091436911496567935833103791001749895520747537363419440694805526503224111170880974361697984448843430703937121048786321298714795382189660636484977898929227251342023520871348738042330150536021147240396092232615112729063202831481747873159330241637055533929162844944762671205618166524045108541784281394920548717211542684728908094101101912960839564689579381346368473107295263967217765300137435280252367952895448639141814429052153408000276422762822478645119348946863950214537341920418411817514242835940296245275087729253182688953441922377601121074736384806959169209223792663521282233316105269890527411140650733346749141028935461872352521919427469811707403504040115784998808629963126091178503119155873658814106607897125740053684434578361575964486212532704359799161808726573341164356605658261681970680899467160965143820598299876615061322587433990666747845138907716279033944823096171380352409940122536176717222718373645545578990598123980427492141287787810567734838574960537031877213356255795397829349331478783629789066082964092542286414979763439223712166174449240997629809646029908115687702313265003828271896555018621935277244272877642128696578434159923056200063327675717371265919087076370936532123620823331120991681762507876850723821087746944175329386886532872583421015792882415438171009194344131418360104966858132258755590675094129131806561554466235890502519128623171768714503778894742903968584224545249197029398851120770446020434348849405135904655530322082314932164880273260834492366775927377316800089745983542064524259532658132375041072268695961697956712512737979296517861612209396773045009400516137691352828831287752674749548712745935334635235098535808271009793174309393434395451219286571506173105636315188792525077001588733055884550116633790657739939170301254234799266835629432389956175643251019477627787360764220119074474304479171805819985317220544122329696969291451322073002497560782349410265409253852038276903656262715397100739704797685064250272781575522404511775898534438208703307887391630778960615632100837360231740784178595601690929574658650591232179107900981948779713811015898415213536506901941718917260394835990680571560999013020666263220751044488549560336088544755988203750857083359833792402609525037984186810501790089487297398967747934698897622864771995060737239674403305277335997407609507835846303402804262486003929422338265360199373184662346645491356505783518304780219896805152081021245118316492216290709926708195714962943261366542376650232195421364356786082575540087057341150499155618737843991375300405265934849334310492155044333944217409545547883226896307549221451792159852489252811768696842841231394869314356865285596829135069286006939123588804370695217967563146056743462304852111128409023841879166537228377152082007470597840674659740317879467527594978571075683358113074799029638766254984592336794063442486258120298469)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [73348740446759188899380,5568604341250577482639268297065993016888080570815195352515074736841429245375582502472327438073742496929192899983373248056,336450965775600918479287457769801005590667588824327506082833713837148475725071452868006394853819653041496305227719844732896126558,4605885061461677926551140115517718933906559427145886090661813617204431379708464389184865600909517767403742861,904041076412779016864335375218072187293140528440518305,12918695272619501473692082843589406854869388646203987845198324611273396144709885333587823499627822747330849302381736853995882532685219878258849076652678319557070242365113941784245510973093,264594297901469294821334524389027147052115309751527374310366347921416486456042300622775977,4605885062281963697940140228072775760858914128269863587189647550037058472971028605885869027686504175917082283,4605900743502628770633165135160881405836217273868488311814650180174081860877749305422255326764966497679943341,68704644766826881065962341090069484306446368795966006848890582,488755031095164003437989609342480767573499732966368322463775958814,26693433875177055782872335297816356,24097285393923027820078828769552168,696981372642301292319605673295750198765358,8029183033558495874372823995046253239363446575,21454297005868485645735775629510182574873650992,329669314608361218967845494937888499506,15822062327619760435636608608511910,23729359548308867184017236658031531965262407653,610769278558225060684955619499947536959171911694288904146902856149653339866230046030175926490241186188305521172391912,610769278558225060684955619499947536959171911694288904146902856149653339866230046030175926490241186422497099842168809,101481453003121538966898072862695887061435811709014771282708524667437608414828620357320419097520394505893481666425905762816219807284276493338895425054719]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 31148201600692885242505679300848655039893526032114022199899321615402167366192391011049713458414571375960080515125965972650510306719691908615058176942978230361045431150452840711209319859769651298177363677417345531756814090224303215641837836760063178487362834618430477830194240626578605755844956592604854235537901614894126369422434019907866566280897090153253468028095549543056365227871959129463613221329360647403011424589959548630345858898495045354918209362543398965548420351547132573479897707320208333077680275290357150058326661712171727740128886539042353404748845100160880304168178822567260721347975584357207856174979311493578205497733359987565616276622450500421250791499591070673638250878110131069569803186626253160931863116105377371734125769368806726634733055755986396195296521411977385432454622345198895393304141329250378995196995549421094904144559964692601376626699061681291086810228658451211352681449876436434927574665159060279285638636336992293666790613811243115205777191291680425092658682278878578534974300549142923469220429239811975672098342476696769667375944800460800198779830092852142641743793078642334105133302183251832870414656798096886634792429045452367036886055518833212487049056298482447280188727133942364329942525502178698586165358313192560434687177450924860389757390651222664128905954367935077448540110619095688861667318852200430185072130604107031814522702169781985955167759206068394302594141096191620122306909839965284551390933479082142516465305282816375679770969809815651079776948798502642994165131732991414509590375316408035500335473756275610363703243906754564312457030948108186247641696716538057703022995656353737305562734966491160734315706325243141635842042113881403276814714106134501227466333602481390040413943776888072162060579660692043484458326874730700989424537214546026094133101284443715045144588203510861841301338585190757080237382809047457529628643409326849365378118961285146910630885134306249007803806746647092056086824167487904107616956656413710193772332353587055151034162944894449994826517192965943294619459465040051657728836673305786601491467758316803724661587391018593564931920381234197867275537154409427793094563282014592618521361176287616472337592675905212461667392282385115946109341336474673429655591946863300961303016894673874112735602266088334443984360802459327601153933109564046869222511798891176370807455073361357718092463892177623271662393348617228946854425828668111509749951956674391519274153572272317147802096945632566504823446181684349647329007106636503030429735079488720737964066974136383174121978144619745810599503689884097542546654803973090783678219790402554012086244222136839829045824478761142397556109693514597889727293863673683868413210288184434068654588512423978093114167996247904075679218545838499243394453195222339989715573755636363203444028310369973248843443958305373273827963412620825788525739043092460902201)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [74556796699002082603143996520989689570211415001744250994494977557330729964139409915792959776640769798374722480145,74556741632637304606968480002732686388883613697626717691043789203089587225700862592106156798405914344347918248284,6253327192674263049248001949001313028368597042459292215739,74556741632634023664050223204596232315947573391972851861822906411743261404256608827165309611977053475345931545061,4605885061461010381707085954152719269833385759357167792367791106047639416269522732478105764729582238293928424,1512245822260856114856127967840206203506875572064989928989405610714170017652218964564518538845520842539938796257328185005413077414660107361430015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 112115300836090416228130356591809088341191888448610155037944963746332627488424506623935505481888432893096570027034940123353870699737887623446527599503675001391538393674553938371432329140294281160119191420557940018477851318138078567426352861075563686576481427872751828647371162491222641844498720992519429252147741780504670343162284347076043121092530401400897195081072112461290973692348441924659339678608671235004883437316912708977184321920076382443861470871315065402640502254408416558326505718454656955788465333711293572552479792732887062299644329376865613322846864236844297152940975658186284589797247764764193252812726734423901210422579151860229738329909351997594065843077765200107760245378168712258548854538979174776454473027562539214120400162493897591269066953756644054280117759581905513093023159454984815785805873907630510015863603196279918811184446606596988034471454298928332412027239666437175377085394993680336517920790762057105374797766138034701876049170253127134534311753001227158227760970270304009729148020192950313895906816071846152713255532863677358297349496794890529994227447365855396844104735904720758601385456788627425632944100098280493093394449094087151723941329402794781262394649050106475848486408058633733973335176128045291512806831999169815283749294237618075442618915238110840663904611522706865155447555042405951869492693879811943615381855026003237186763115077928246055936935479048482862984283541945772879391490588132250300393501594895836067030598194024500483950619761533378768858216200958099161286232861749875281498366180104362271530485113630375796612756048659478099545636570703653989092921487320553593489565959254253886378701851875769647218859090726684460120625282791263926793374354802025015094601536651811288789786445755893796196267104644107815776404933268128041839928630219143607819330672104210406316260791268645610938104517196331034495880218657163930282593707114536493661792578619009157251339336923632364972338279101536803530899665960805182651718752930736655590488893377759336563575474568442405924708230771416803487929157820149487580317356712329252640414244947020642481193078158195606107609420309718567349206937704339496534335463421469631616808176990841164026564420855846861095345041051840618108316756226815043742197890029991447853984579904514167804699644483394752158929079089599231638646054023178941714322003643679398032356876072266370456000548721677314682373711214553608662943790161185941596266365470520250415726410230762093253699770059414739010496402206971275104683709694350085679047100569715823737365281502707830110029935528089337584437695593623255039296580941155844390289851701860228632242889364477109468016439139536152836238538497020223838141679251178313318747792982371022084254456425512061171795378826350616557791784058060143996400193177947330992475483313668356)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [40891873363220027454017541120993842,562241828791627243860728265887783113993333222577779271527444364338927479094353618802315743902915012700786,68633035741165435041592805894504774657389309396701571231377485881216733287884963232704558579482471028,329668097554835395487708124712564959862,460797121879776927929628194347018698325731819419200956616713284219,186104251986539798367041493800747018876,24989711368123716838933761386392189,30587131580516086306458065924106879,5566462334643317376,5062059176377821825,1663917155695621229155599886979,38944692687610242995666165464836740,3723874771756449844852794632837,38944692687609210050055631767874182,3367337155829644667368828480135,4605885062281963734612756409572095897857252601874361927222567502038440593487229292072937991741568243261254280,571203542291130127990682206762437482427113254381695463973107409037593672004399310655889887101060590873225,1125550652952028461262304624488586774728217817672100491,13629867670928714643583186154730247093085737093739556758988558519451043773823279081845802554542174315535214449493801702298985130828606094,1236470341237230963119227395339247233342129907537848856718792507073356637977504863329460325573419166345871,1436887037817457748089497014806745706922935294725466768,24097998596086336277165312290073236,196739374135937421156496326039563250326,13634565030145194585845972088277159835375220777737631836823,3026383171597285222090038848610163085302833403959330540999232927246409722157231016726060600796726181927373368349994101404,460610477334201814514510495,329669314529125803341727607507075476129,329668746621658108987289276138883918498,346284257699108444012651162648282475176,160190229572317863665636563359413840554,25513206811895526584827490859283180378419394505133579835878060,30506001942105611731507565879405229,319035409433195970132219861733473266355,562241828791627243860728265887783113993333225390117041339367080287502260576867301686146579787380353510094,247184888090950011576527321648703890037811747017791045592550106366002931666451879812410065,303082807343625027203054713208815495890,301755445488008990369294495232922069717,2052702877198403311497811784128642636950231,12775421639008126722222880832789723641106352980366383491801,939077320055963003553875765394774137007062761431390640031236138341966477023824081594581914188410130925030486292716227670082085381204086295210831,9119512739005315957408484607986985459721135730158475865021992592750318140835612931301720991285355998764706648,24826847993479260684921306014133081,9119512739005315957408484607986985459721135730155663527279123818227838458952634128432925737599117772105821018,68633035741165435041592805894504774657389309396701571231377485881216733287877709677786870804434234203,266530741340423424796183561041568344929,3347533743011735260961565682533,319034273459795795980652983019463781223,1666098242473152462940372425421932816608104,32535520613768946420882079544453996,5457581766495558849002628235994190715353504509067151439456731244075471073133847304795634333732989899367817083657931729774,27747505066844585657968777547197295,484816298871379403258833786,41947994518294531450367311323900798,266530903649228738422095645185261480834,32535471088914853321912208305990531,17886809346155448229431516730106346091168574342,319035490404374431752142273748581493640,271466519819644320508201528520288705577394610572428572141473137815287351332814297694618050588799439624196706089463693520482184170,13384332785133133377333076235583483941882339918379835691734106823302885565418932953754592514419698,59748391993649966562984002643255677496204084171166405398053613922968185855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5631050701258524815764064051011091508547644110491454150986311328537740012841801620808009965477277891002695940558930025500029353816653278378137518331198294629683223897476025408272244257216080949630862577922701314081693780686664290586184162912908456556999386615194690622441195242113225503763197854992554460078714054227261217191061789554738575923372041114179324422807638529581936627054453267203068120379287815665627519869206154302038077455208133747912974678978271512332993207078101215605993786798328732536978552618826381637027695797268965268975321075029228030605257852866111596123198991143518400653581728917565857763395579413800242504519217330000899177948798570978539089856459175140178781494498061432404120234521846422956699020576217140676279580274782839882836106025816519671149113112305138030635765522063877195766933204540882325556274730058712330261560849355736012545557095419407201765979098642637827712314847182349076848702616820653661080993345331470123383550691866786168354423341322194753738166952284372536487544514529882564854017020872537991362490806761445942634517117528023252861032107563236496171070246390790399507662973745275424901660868553430917936283744876420120948541857755744777715901243735596674857442151960517106097895020451271698269235513128843129806614880131086969047961287693319051220802657373059812515048393101094760965276714659427195113710401986441690753678202399128788639481022413789977891606429967030642496654486052995997978309181080524471883230115167030087244924132584674013341664832954101272623353566066069442909487343172479183976047167821410215839770777508037766820074465729493959756453778563849729017644401943990194229645316017881806414730157429635560575124588211436622279374708616637862237727129848710771908462073149975287108889890115508961747349993537381854456854588874757173594885877574613669660104632905232168021037424934801911164211039275774507513952462517282255024518248310149747664083040749363349164537573099339404130830146786711815984893861821760945446879534459270464576537963283233301644794293939360490556672646443825739000237454269918933339862798987581737007892710414745638695355855655048940869688613576539613275980491182977777368528549427486567386052147549238362718979232689774788763516133159237810498673136173360635956885847673267608278281257851584259085662464949081864036838124028279716456327928723273208290902715116984853836757234084680282776405977468241849605807896473894252711820761861469464400297091362248014696371216085465680126171704422445061433996683555186339101335032324502817490269585310116012313115876927178922628306848778260765824870382559857802320953302519404475535948458881166463873026598463445018623738316720168641848649114281039274424471551187021043520359691991808930083926127384389688399691264043966965274413494293928804503160783864748293366343626923509592780153122223860903739388464826225932606347721708575805729337416134193723119254023106629597811137144047552887243804653248125984506327069746451851676048949287529376368825822143409845487725172511242362707180316525777147189617574825760145881464855531545207880578225389839224957)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1200348478580439142955623220321288379319721921301490694,3971619957828740174686186482905,319035490404367177754430598042698657000,898206274649040653869001002476652228537149069603400490477187922365021415957852090029263051117463104236782,199441857395610493929610625826609089388167956541245664718265564584259619953248675761237296,329669314529118546244638725419421937066,639580938469406029471919536,25714123107284477103893032665637072096400211885629309822217654,493794121558991806225918665703061079571163957829160782477688395632810819272444783809435657031356240198925567117078006,3971604241645385117933263695355,8028965250185210482186376722651674903346720252,2183448405539402063609773149611842215357951]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 449365709951112663315283265977255327956421406004526340635813738694273220486018121792624389092223063346071348053783837196971200672317054222608915297397072209021942427512140200876106866956158145145856374602478093256935703889361915174223906887971926850694822601933409582890645604968538508159349869196113803151705844099501548629264516716052333371495291087418312913782401345695092714950320504253395871922464077869548830900352694328978165077848269983518638591364331858215560910058871619324436439078371167878181190566365347453880869538665351171393775124233724618807807706682769611735282759582466227618351014799599632638243379786824921028881733251551834896298008028869968345738200791584525893642341837812972215922679791631555088758449146482760224565437194930782197625941855236642572709548371414028969245912280467549852834430868990575806548361283194601287660977592988239994801890572798687974350811791445640755619498248877346305287052544305644643612514936195461097312062782772096808344391695190678239864755582485705246071197758487912520043014317646117578626797072875444763232597174965389635781933080752425555188285353951549638631602646381414142766928310291011423800695197139265697427964052365831757803808515697418374829744657350652397002336744133674909121585678804129638359407875476465683788271706179092774938464852028682783473824791302355048933961572628081259996160890989591518398896133554805959427010695457217597286102541567451968544789780294912536582643759369169423094576363283251471677620006029296573504420413708405387074126287310601360287626220661975606694809908878543765442802225774492686267703512959788499922572135559849744079918590563408350340171517202264465360676565916732539299266742671443246172125773360519279612995687992000340651374818880342432235491809023944698293208059896898935426770455043881893649651643691408691122323057354826206488540142417437828890543283626523053641199775435114546684791724574376452961997181909559095135787163965781040975800923734240356527391354209664171880594645139878379747026212806607961326012090691968982654978102406201072160452368975950248046381926229639354674735421797518408681276185042096615509231151078318744222020177183572294718833825910487116877576720226640863890827950211578498320387434500296739960950754647304649956916357599947113145832485938755442994008468485000092381520260656957822736091521794149972780007683362299454228723566868474177818478888936001476593186568865231395090171629122432331389654638158750611157692115742216527760721043470272718997456127727792450812266508168815470331397672447371387797752397140946596294675596619584693410113089169477647385081477586643300137310920118771092906750573323534234036293636172240687605162594242521896882068556016797314630785152777305144865442401742224270526289973149410103273217059129659410905392753747007119196976279854693592107478453180318992)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [506876873449067752930530582334453857057880210844989185778142785036,329668746621658106478532082114384899599,4991675296496933422904813268497,38944613459447729001544549563117075,3763488853013401885057635495445,109644320635869220442941399818584064978202787316954487923111206905805878549381398240714626776369835784,17886591608646533166635421320141224239601037068,364892720602487060701889076130604986175,303082807343626236719224161600209694529,5084113544400501239179697995480685372723354287198982033697232379256318047362411830842065308162046637234591539670798151490,37731557252204759018183772080728003385498319632989961967446626864491730513613829111926936938145147117223685500739,575683031775436847548304258911984684251920282098701641024014345533019266744280081312509310497660575264580,4842027617127142868992767633945816453320624104673282427729273538647735417692872924602752522590437679224497124752220073797,4715995396304378736603116210462223284327286758285057509711642630201056493844727807525838751036900623519952710,1768272070466017667988500009475271751391873178890356630878178772118139717339370986861859712840,36835223056044292600528628558704457,6863499027326021450,2991016684284153768426137399116,329668746621649643997866837304199884622,40242836246230291235576752327110479,1664287923442523240705803540253514760372867783187771216,1663911104720699050871014666066,4600125158151171306689043603953824473284306803604608395219613127244565702658949755897354086751477121646227033335641157460,610768827454549121126489797199059508841096984446151033277130405736848198522735132679835580591571555855511600018599765,2177967336576298782891137241784042115313494,39665890239505554382788753277636681968018147473684083316199375089811992131986067757056319858425971724728919186590397961973591,36195346409515417037305576948578736088779245895857755257952378901332587701781359321421029146388168864258919789923943078539096,566724052806725630706074489789710907139433700109763042884414389129164099259559437530985800524574146801497,610768827454549121126523171996495773061137120979288442913103617246805616084907887279323051608572330923059151831674714,2387030100251904593313351380829,40242836246227191659959081292312415,4605885061461010381712556934771339885847903177436462804129165596401486588552906452951093629663149631863893858,169927165953675560397305168095573066693083828286035440450552423691760275256595527451191091824158243642079655620807704582165737369,4715995398492096716698379739253193767516915466800808926424994159083998018150953714707754388434078148233113499,68633035741165435041592805894504774657389309396701571231377485881216733287875290202581961480511532987,37731410423494066175102189007954078431382179736973218058047162585142191248461807223164481989244032431695396450236,37731410423494066175142935696148843954407746325087528922184358120315458498760127325354871658156355274609229148093,4605885064742620836659794346633847524873082327374202667347712682249286903726718687911654871853456755504820158,4892628003063159413461057777599,562242376071645239273035232726346900961825055945862850602177985156630105564199916264300822024853909516224,4642603441139976384739574527324150315073209363132546857295481988904288531308657451449981852316919243496075201,4642603440592963454759203960910800225008850626283510496023207943600663344555435868550845936459476296544661442,4605885064742754352145827214189885903877283431656390624792107122374898598916331171479566559994526840102432707,4605889544778917800124705051482700380846933744889006317026222950099375965126447318838118082925496293889519556,4418377247706220107204291915856507455630621539823581652108766058241471829585475761885220230203878390043362703850982191045,318173759721617355399636041870709159171713069456483817275066835511638692696403392824888396790815612586706848015105004531588640710,1463413796145230790177398463977999554229509333010776576466645166630445835073215187918347505998771373953611718398842012606229121316034097100992455,4605885064742620836659794346633847524873082327374202667347712682249286903726718687911654871853456755504820168,169927166044456548054154624206125122081336525027505295797530329915403652217331915005032256671584904615394044303986785703442886601,74556741632636210981536829273575127610836927733538122248852601654972501607319567958019341532643439308027235250122,898206274649040653868575947313840660301437233700491174049612776071805296194223257447355669528771999936459,41649108592760665597577740786202320554545039099550851368570416298357265377105202892046564789603560215678650199231686961639372,39665890239505554382799953915292095866782346977189484684590220189098765083322208838984077003175537035865130808924866565222349,74556741632636210981524601089049044893019119331136711424926094743233571283726389624813398942322137917258972901326,251163473982228304713770379633878456758615396224169827332073818181148207642552146816675792,319035490404367177754430670610466090961,4842027617127142868992767633945816453320624104673282495134078126267087249103366648916332056715524150100448627045022412754,96427464940358704184798752240799692157618844577001920717664214,16855482829526624320988288060874490313262432209346152271544017801266855975143551819830621146460131,2750745587822747115615956222396511847054275723685437197036160667713273446864099261543536722100223083018018562852047853378124839497702,203161975625600863870652937850534462310150848393194,24132150539228113714670688767141334780863066097,43833805884011015843826,665272821462549015970601950134722455376786101988087613436528140472127402473795685741353320060246795857907,665272821462549015971027005297534023612497937890996938847589055864787061355115351709651791817215964196852,110537407434727218418868702197678658798015048406890855976950594528860334997778917849774585009463106360854829409442916271841401779048786538495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2047667694852020777743880285190117892553024105426459077927942666121438472078238223262901766610426038220022268817386493780936768860468181675105797921001497900344863700258642384315978291365619519809403982531216531174599266854602223553999572506941550833701249308451427475019521002168307879957144939328524718779532649512434249469650981197861299496920487769027155812567789347767263529038982451179821824945628279884003112234394277468472453265509053645658694650058840192417066237446722887061666117827438315389294151896934210100392016025442602048725342389432355906123984269552796256282389229872720884649572649182332955713954928681626899286305448976033665183595575475515679683029242444138664526485822572179815167538418223895139843158516233237592228283959001356255809537383727380785495835972551241995560441859661673669927173862622859565381037671272854223695640853068963802831846787701914873927178398064959388006941011770493917518685281782086288710343019341925926653651810894812465757732609909471937792996460443382514522389959981537159987521565674003161066328073911703184018140367010188434714748477901501088338433857050498038897729141293154780848607814554485939446753554693014212413305136166419136893478050518489851864523180309519441037838505264067716352842864927151012291726004776154960506298865874921956742996492391838991097533849284188184658633962007888531875627646518538355178951523408964567028606059043629710062782042249653316237262617921618992685374477820509290441758481933349547306167416080821015414913226482364413558844949043036973524915183516133898375865925962653408650834085938226624090472487075885946132577574906272336137023168459402388624230598929474318604991167483561548338987806838319940562264008673047923867647117396662340923462926802763014901130596615700185954658655985824510416839304463586859098114865124277431194889173268898729409376909655231249030384747742179269817168269400209781000265710224773667916718906737153574837036540554442666050645837789813876781551017726094487788342260116233022651726718489119484860076587691773283170655319396756797489957667041105216290333733490710703649602692441702271550083151212701028174947251064114996821827617168127261051414519888141605799530558247687449457180141357563822446491745731164939697635042866080971757016345111966706595143335709557019653914407902955243132781949328569070431135742095393574580114609236233694265031624515766786612902878156117045796785876689178927595818355686926571643650939129903891690798248248577683111675613868164358957444790574989620605870332532701956959596866468981718323741566760327389293364744161218314270169070278213539594798277145728853711524302008515707650129396664771491359724867627286597149491114883599473826456440464745426842745919293810547669124111911108462553655499192212204309567727936688363960458143943598959093446776240124992403283017626651826581460631856278889068335654173446910257441595887267329295464612006330973148425495937325146844246269480272027351892379089245165561854598774647849633355962851035629423555537477066677426238211218739916897195679457817934436099142104733964617199591032590553887857418614152579728862290389053976443403357896453332884397017242521594551228615078749939379517400)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [315253780981579323115898837577074892302577244073605374105627018444355999938986106590338452063948000036623958564515919,1524593286639964308753499630086808519585881,12383761323326509145981638241215526060431379279300268667020,38032207385335368636400775950233386229066527647858353206287312050794012121076655449360159957157227623322170273973,239227716308393425302041205678354756596204448605033482113502682735712379714251345803882772,10074159143198292209233115087124627098801132442806867804524700192711457740758749442571059007884078368472707349,4605885062828409268591781202138723379067707833828208037938352083475054144823771202548690063650618528158462231,227291958634558545890312031722831056433793500985897136894931547290276551785950544791089517,1023672718089551786119622822621078633827297599441940980270351074478204373101352052305977447038210783326578,135891329333267850819474854503904263550780756184184425841858069785774287190480706751686253720906510712,303082807343626236719224181391418995065,81210061213690065426098870866054987228611584715342726249576189022476489559789511238808955475070136744,37731410434693336765422000686250823034625608796796456163868608968833886976530115996762095671747581110229334602199,460608559431332672772878819,3026383171597285222090038848610163085302833403959330540999232927246409722157231016726060600796722555149914524462469984740,3843429330152660319045009497168137027002566503729666451868062859001890020265076580873345063332593822244725118358155014651,6991146025554247680671687623204889575974277649429337642763769785086963986664670068485708828299022292175925757,3843423173288431877742908768166915688958886703371431960632437187463834669045787064381195198015126407915448975870053069311]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1954206415541381523657749325063520872084787775291428365025714190732029679929426697541197138270878454954462843851362821028725303838608298887993092807762086113918884929304901836009331844673679062281318972995125419495472277175517115084245681253261436434272094583327785989497538050895923097513931727240884090514530043026712906222436096153082765594128778137107891885794401317603613681164479741093320880887341484814472696301793848049547276310388883151940079412901692560331884699986782925890836214607422422719090658815417081681865860980599246963299832936847600657293893047269716042145542483428895752041462772070071224352905605403357187817475888286935125956238505442162777903283426806514493082842100498314826784617866598134593766230043600124855903010598949823382413789492149904151892154292076200315631369928893538156911054237786968851532350065825291377506409106662527076046596995893777254072663443784942876101095154854489236061058130101334058930645468935200625483212185566272741068340096072857077669382508407639467813947062051818126885294684114090481305424399500599610964274656099603340488067965078729755370717352353061643249687899209236570748560052408458202445488656789820657073882091063494057739085050644468273078095481347169302416830569275519725990750398668109912996691771393530894472470025890142684767083739569767041732803854480203451601626184059617102115200356044413062187834768239522197145703930732286235788720882913371928440127631155555858084907994600507019587230214316913402447367975394524342987435645174269569764915915095035266797769232131530034761211389867035209820141319905641223232974569256666653476847267772950318711889090371142208156899662822584287445470417012623736640775087954625503226792269247488766305972526474727890308207608641195462636040344551340032192730146648819409167860407594534544261228123981513233729272787778314851450432927425595004516962458917551341629282436972733588533548477023860821266310201918492819203515534206555010675465880243917554755484906143742103323821825213755437745170534609594790480811057743969184057778832969365852577543671689583520447319645751928798584981156067063658073438543915891459904091195537020376951283509340091356287293730719340189994885829575495366460732284972093486130080199210413646805778343122209774836244199360030063021932184794795513919759157380275396937417448108238682724806225246157288801307302870261486523771745427515663705470407790130607566751980812528119122809663692580257579177482527709630997778207477409834082810395592082740374520818415072312956211521297356776696688947752575859246363664520449718530065901809651678971141974454177014399630970702711522266425388677782091928999506006083438035331234686780879951257342573128823200612510907894335264264379327992654630494200186154792557352380968303669321930419743572251487939276446220721279457944130718231656052913623853172208672782930755717675856959588348351690298589421958166196147434762122877518573614818224863677431761)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [315253780981599486013399082462260899292158635908931569101297811052323222390966170494938302779932666099881920860107339,303082807343625028236126404740601098828,3026383171597285222090038848610163085302833403960434928272607439875202199092243005480514565421846349627988537054553289295,265862475864986438501787129623377097305,2482857681396803834233300215789814867571292,101031632342183960543217971448179864237,309095714189218587008568919133545072709427987584263878853822674628267576520715414750986495028242254633679387938108078,562241828791627243861396087965879497790084735814050697287090824097421793179421997635092663345738795823804,124960048594915989516555520339487137918371288994377561068158090138954184818374895016829444063037502143,562244016509688826531978549160104739673405217565383367730043603407526228464335526211237223884516766102208,4418377246503509383701433111048607591265373534286983448456118921542489620297071912604061939769063539192291609026991600322,4605902984888276263644115890775088118804105722427525802848430908376174613801853460553629591450279915955532483,539352691370388196680211415508335357694922574224350015564580140418182315213608295549222408977234763941956786577322692,5084119701264729691683803545171326850717546228518603585610333305783329945201611177421969929916683473171884493062013039301,620619329150458533118353495559443738845070853625233445626861518781412144024844306601949921391489183358866942828065479,4605902984888276247336886240301006900690718762691444605463216985708781140912475833798658755323927277808497352,75759195452936011969710782786688532160972550148392161259357372771843269378288795005222355572714287526525544805065,5084113544400501239179698295853866278294309931112587041510815515710711965741666120630324532264702098456552576043473547978,4741158481264373002209333291289448801979619972140890884259323898860311046219995637984916574524679142430289928605990499019,2528844688204157003785709349363658233377063977983936439255227054468028328670378767858314829122270891682795635708364016702708389524181,1377623212093745731061033737145706190222038,335774127095555803747256034522177920525122134488383647396431466065339033867536288742455550906935335296835116999056918511939072727,91605277188717517923827951332857501565724270106880457574724314,20447125212251384746016666298659549,84415795508103301034608657880075514592,270789681139599204724316658733344190040793603236885592509191546925846120049172367040166080175358273721231506137816064206464725730,4035074530225204137472646022170292119538192552566178422067159600552716989398134244512780348815507248806072160154588558054,12388561709456246467183860416174436132605130641718768741433961342892215604528417503785734383180376852843958720211451258240619566452938735277788213997,9119846463706431213394589522777743792334783607699631096044977936985128639103727973380703101568527060666168053,448744707056250947868010315786305451563308741291016131203848271704322742694661,265865153390661472520890776584693756678,980098297141749326438766563658432957428500,169927744488603069700569032238932530644520922640315115430472842548516001115294716182723521805587163959843671255895762071768380182,138078580090647915245809485797018787051567475900422760328438019274665906134950737271275839815814755095,93791043182587628097606880784740204861897631916634243752016667484603063756819267526165493519877927591591664337994301931737612693596713530156,2429028579629058427860274030255623080586339069532573245284545682694582203050025450918019536439399364270531862212151166251638791975764,464242616911695946816709385627953369217354153376311697475320908613510651882549592446030023567569737433009498936685399,1392043343244382161597506759625953502905169679526282235928374369777072744041855801686696979910349465456137352884372112807810390143864,167502849402004962657198601616967381909,249915309659224616934046468297003414422,148870564044954725255556917208207108341066630142510472299789086029734639592529255719580123211471231808255206605645077303426062656041073619896,610799643250607912336435276185130448501155356301701557170630815708819450205076707710576182285780071488490443865863119,324942972912655135286252240106257422579113478279475615554374769827710020248536390488770411265539266837318978053391945168352031726,1512275599071721109983777682662129783253398319552422712167288465401806725418210562282157678157388642946377440475573633169992449922120620292813812,324942972912655135286252240106257422579113478279475615554374769827710020248560338654599715440756952416987867066952027279001236472,40988052623969214324616215151633046939101823057664019457572200447027297725748410306572402496066233387154708595128879601005562,12387878778582479354771036076588074450999229216999754802567072956980682770199289959354883054599674327572747994367469518223099180333311460844392002559]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25335259893981879416227520945241434580651620452993501533084688313523562792564151402410467484215899448200469972192902125745303080378305387073904419473918106821463233004641851508167146999867489511432473448900726285817398760677341407831090986036275434183120301235244373384160123961924278949627599934237829441452192300443907744535424042254165084127961100957347301769610568108985158632341562511489352752941836585622192874187709836259085806275818556492488157845459256625206521038101596893317368988215784968356870173758323235042457794186457205329017230166866502095525216489511474789964578670386914098403365462051761635332321891717980136247719711870719489701494857867265267262462248450456823566689410578190550822765758523761622724185298419206241421896671470439900867227457830501229805366219167303239831402392725891553039154931585498833491070674146747853445845943644204286460252806963110898446667411881405227702706256797545460867323798152277784748350289056093974412805424701253019973389472203508680405008898927373657993591496014639265699873043030004526927126436769003118729404166066191828387027877300134177813424429931329054387806422291181038044278183804137637196735973992338681741660572882696135483637100839364482710425486266955940325918505765770225011601213779458828127539137543708573346036682679984487783504649581088674997995149389706134796783114181827866947401290549947669535894895305910644906984250612289714556929117746955137406259676154715532175739374081757255387988910623113725501538784526341395912626918504063348181705336872727697479843519863188014766859890714354840042378584914832534717226509314559199236802481335717603214829124279797943369059937421371379979532296756579620769118567378593637681740030843565951502422917936009653021795870333345260822616993389497262977188994255738581944319456893828141661038829792935246384898729002354968455316869252973441295314565188487115683927663758152881717146575233134160005453319693648852360830565799479102248441137092992560808884527864856684076842159558441803827744138553718815277182223897615870313939421342946734662626957102353766447406201687556968489295751248219810652895602718072995245152004884107892622542005437907752481033267103395690364167310950337499248987028245839871308725210623597542969127839796333514581988918121362958249225017442379352861104257623904711654579155402404606181980851974735138600093572262352442491260550562462538454646580212081198499772508128978953503658304076631588987764743093389396859580269180001478903293705872180280065594230932083813780405790181314625506915197245835201605906832075953163438419323970829140938545010062513662370279827278488345911823728823539006550752596798941216602114144384552372054802942665187339864403780114138462786386298233149985136239136401405665205462563375205040591715397728362239119042491234970660753655357531094394406170498309086795447609774313157832798124097586677481476071559082919010200562904973186017398739209123318343263427171998626393282070861044972564031098623778076016227465737542024110550930823515917040914706171266337194801658976502490885750245755538696353859959861334731088646704195128140385112044881082217157450024901966781419684207281076947699700)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4605885061461677926555119490647881087535666169110666448572273316360048453442866526437132781251667334667548094,72151834027873618438691399052859081362068503568632697094233256951855095927256062109916914091292627384357343049181,6920547403661905903560262793914914128104722888977476650695995266768483751551671149115492809568817681141418440386668696718255123810113831778751351098758146405887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 27759156477884295916571822062373436003890144216422048008064957998142980134107301389210741050019795969562963328153477155793002520079410802019993476787833248338481342231087112857959642422225765052890548546612269995054438120082727288772600962495376910906522619416833625280192399610163125607352249716312283963146751330707505053041442446684429697110614744041787006950223394681829327484333277700545315222059422457940442504984933599591386386549452306637970899348154234436056177256697287618661814154663469400323263762331406649430181080445689037178357039080555806280751279446343139686701364131509756031995470463144789316348785290956812724513187836002004699543687547168204947133688647296829145000579392479392661241284387065079054265657109672660620720204651646240995635127910936235149892766650820920214123997088505919629836063275472869341316168703238676408888659588776243645589309964121135103156213582453470420823367715666017028035594650549878696499813686581428876065046442548444317607977253857899687443165005667266872656461168400146750084145763875115897769465532495222641998712526065268076802217784927799236129875506636031467424170346828151804750252591239998711372090659154719711746949271432786877931658879168694671493316828589820586972274420335883710918314783235726458578637935160777209497475843648581139622645473279271527347822507678051319134561088736262835254858833327105268502093284863442562707182713113763570056251476906817642434686383686258971353225111371161797057804605935125307093153567147000700793126172233986393069140131776427700694327970752171200078480367031356277801789664369867846702408209045295046156981658465543654543218877831995654479734888830577400513072334285894233172402900012318436169837742056298573799425961754720950966792042800204405013624227428541854147809369434091378864874662076652003895963825333971343092860212301511515239484757180583772917421090948276887780569300143989797186355825318054686232475241134528065571561951626795256999430872502901498836679518789488843342062513754748782842661443289242858420225915334817827189353265308009227612896047450469557440365105952152342866028622412744271293832535278175734929318944571859367352838524193817576838255952872446779234919672812483430282817052088250146593692085970905674399317017286147359790826469656907265922248827390731107357261402692072409978136405202094469233429628734796077035695133211837533164751007701901603102347452282037780228828815165158171442841829524762057298177439677382865299895231992945120213320258793052500043781293495332760246944173082192022317612147491076663148234204909404725143718126115478351805177951747705126582685934685357735896642696514359121510044970283538927226013420762131335824277058915794969039735360302864688080505444783222185900550146470760434020470709926765434891566560944473396243220266835575579976523972991112757017499803290)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8378056120747733769725684313294039875169593432214547269455259506984464512680089136028778089264850]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 211 s19 13824 (Replay.Compact.unpack 211 13824 452060937160173246171102460162809320860602090257106260296725583260258806811328059857463237497572685503502430824012693510931436282092665574144057974684347932626016135307053133566634821042957287720718652572781677469047185190335520902963072029398006227570701054242759744571023260693110289499742384359635751996717718172833789669480955158582877948431052552936222329577027689093245874219177735986424889614648204372792075754264105917567898843418599029148931454831579701827953487658234885910968590707380278864649180703368205793440656698295042185035693001449538864844318861018072162429598857098044640693230348537004380608378911402658448495842417511445014071316039116903423668700201215486526400254586779705182290033436149465462587257201772137042134036103485593899593807035562654274699416771245243355651206107723202575023626031558672108632683631393613522202666150415144019572861306227744989582572833308727108394883390356288736153203762098969500379880557200188991276805512310846378134692998933209802321796981757781423762407357387265994212711040715544251807513316973601025932467773032952906290174727177986025121354586653267488736528163962619053394830518726863428968819271259635161989077533868)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698475312647424132629339959114733739415525363664676010366306254651400 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14034
  rw [show get s20 14034 = 3622036698475312647424132629339959114733739415525363664676010366306254651400 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698475312647424132629339959114733739415525363664676010366306254651400)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b90 : f 90 = false)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698475312647424132629339959114733739415525363664676010366306254651400 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698475312647424132629339959114733739415525363664676010366306254651400 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=172 ∨ z.val=176 ∨ z.val=180 ∨ z.val=193 ∨ z.val=205 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b76,b77,b84,b86,b88,b90,b96,b102,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b86 : total t p u 86 = false := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b88 : total t p u 88 = false := by
    have eq : total t p u 88 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b90 : total t p u 90 = false := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b76 b77 b84 b86 b88 b90 b96 b102 b113 b120 b125
