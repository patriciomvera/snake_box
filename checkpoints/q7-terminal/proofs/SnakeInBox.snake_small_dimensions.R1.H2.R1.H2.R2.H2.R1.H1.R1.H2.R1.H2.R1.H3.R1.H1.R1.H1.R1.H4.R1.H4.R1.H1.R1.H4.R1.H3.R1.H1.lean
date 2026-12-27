import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4309253) (leaf 4342021))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487)))) (.fork (.fork (leaf 4309255) (leaf 4342023)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 4210959) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 46731190542357)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 64327134912533)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 17044242358287)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 2, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391242176757252106) (leaf 4374827)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4374829) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 32439284441139)))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258023) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687)))) (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672697) (leaf 106107234672689)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106107234672673) (leaf 106111529656383)) (.fork (leaf 106107234656313) (leaf 106107234656305))) (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985))))) (.fork (.fork (.fork (leaf 106111529656369) (leaf 106111529656353)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 48933972287557) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 110507965620295) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 110507965751369) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 831958574674898568059919368208) (leaf 4309329)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 63227757764691) (leaf 48934106603603))) (.fork (.fork (leaf 51132995624981) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4276569)) (.fork (leaf 67626206978075) (.fork (leaf 68725718556701) (leaf 69825364418591)))) (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4309351) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520)) (.fork (leaf 4309353) (.fork (leaf 61030076801067) (leaf 68726792478765)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 906244044492249402425136169038)) (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 4334095)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 65428660183091) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4276597)) (.fork (leaf 69827109511223) (.fork (leaf 69826975260759) (leaf 69826975260727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084797) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4391293) (leaf 70927023825015)) (.fork (leaf 69827243728959) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4292991)) (.fork (leaf 70927023841345) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4292993) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 77524764762243)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4505989) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 84122371432583) (leaf 110510650499207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 980510172677204124230803816460) (leaf 4424077)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (leaf 1000319631452557347465475424276)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4440469)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421443301511)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 87421711769627) (leaf 102814874558491)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4571549) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 4538783) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4506021) (leaf 4555173))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)) (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 1054795642494554958595752017962) (leaf 4407723)) (.fork (leaf 130303739125901) (.fork (leaf 95119232573485) (leaf 130303739076749)))) (.fork (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468)) (.fork (leaf 1059748006745675908585750626348) (.fork (leaf 1059748007188411278803332268076) (leaf 1059748007188411278803332268172)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 4506031) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 102816619602099)))) (.fork (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4555189) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 106115288719513) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 138001394393243) (.fork (leaf 105015911276699) (leaf 105015911211163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 139101174472891)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4522429) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895))) (.fork (.fork (leaf 4522431) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691323457) (leaf 106115691192385))))) (.fork (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201)))) (.fork (.fork (leaf 106114751668289) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 112713432342661) (.fork (leaf 1119166712108040132263515553860) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 110514274377801)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 1129071441495734758279361364104) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306960629957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4440525)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 1163737994057491022557568221270)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136905372803273)))) (.fork (.fork (leaf 131407546245347) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 129207851638955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773255855) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4424181) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 4522487) (.fork (leaf 136905775554793) (leaf 136905775554777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136905641107641)))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 139105067180253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4588029) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4456959) (leaf 4555263)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1204243) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1450033) (leaf 1466419)))) (.fork (.fork (leaf 1482805) (leaf 1499191)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 26 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1761367) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 111611906449451) (.fork (leaf 110512529023021) (leaf 111612040667181)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 20 36 (by decide)),⟨(uniqueC h sub rfl (by decide) 21 35 (by decide)),(uniqueC h sub rfl (by decide) 21 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000320127021) (leaf 138002199175241)) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 10200743955) (leaf 10201751576)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 21 60 (by decide)),(uniqueC h sub rfl (by decide) 35 60 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 21 0 (by decide))⟩,⟨(jointC h 4 1 21 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 0 21 0 (by decide))⟩,⟨(jointC h 8 1 21 0 (by decide)),⟨(jointC h 8 0 22 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 8 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 21 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 117657945423896)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14362632278)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 21 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 117659287601196)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 25 0 (by decide)),(jointC h 21 0 32 0 (by decide))⟩,⟨(jointC h 21 0 32 1 (by decide)),⟨(jointC h 21 0 35 0 (by decide)),(jointC h 21 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 21 0 38 0 (by decide)),(jointC h 21 0 42 0 (by decide))⟩,⟨(jointC h 21 0 61 0 (by decide)),⟨(jointC h 21 0 62 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14362001475) (leaf 14362894422)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 139651667968076) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2433035)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 37 0 62 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2547723) (leaf 3121163)) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2301971)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 26 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2302099) (leaf 2433043)) (.fork (leaf 2433171) (.fork (leaf 2482195) (leaf 2547731)))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2810003) (.fork (leaf 3121171) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 4186259)) (.fork (leaf 19932577816) (leaf 20201013272))) (.fork (.fork (leaf 20335231000) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 27448770584))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712)))) (.fork (.fork (leaf 2301987) (leaf 2302115)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 62 1 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2531363) (.fork (leaf 2547747) (leaf 2629667)))) (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18858999852)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 21 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932741676) (leaf 20872265772)) (.fork (leaf 21543354412) (leaf 22885531692))) (.fork (.fork (leaf 23019749420) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444))))) (.fork (.fork (.fork (leaf 29327982636) (leaf 30133289004)) (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476)))) (.fork (.fork (leaf 33891385388) (leaf 34294038572)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20201193518)))))) :=
  ⟨⟨⟨⟨(endpointC h 21 0 19 0 (by decide)),(endpointC h 21 0 26 0 (by decide))⟩,⟨(endpointC h 21 0 31 0 (by decide)),(endpointC h 21 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 21 0 42 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩,⟨(endpointC h 21 0 62 0 (by decide)),⟨(endpointC h 21 0 7 1 (by decide)),(endpointC h 21 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 25 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩,⟨(endpointC h 21 0 35 1 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 59 1 (by decide)),(endpointC h 21 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (.fork (leaf 23019765806) (leaf 25569902638)))) (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 27717386286) (leaf 28791128110))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 25569951796)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 26 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 13 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 34294104116) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465987))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2547779) (.fork (leaf 2547907) (leaf 2629699)))) (.fork (.fork (leaf 2695235) (leaf 2793539)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 26 0 (by decide)),⟨(endpointC h 32 1 26 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027))))) (.fork (.fork (.fork (leaf 4137155) (leaf 4186307)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20201406536)))) (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 26912292936)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18859262028))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868)))) (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328244812) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34294300748)))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 25570164814) (leaf 25704382542))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28791390286) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 19933085782) (leaf 25570230358)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 21 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704448086) (leaf 26912407638)) (.fork (leaf 27449278550) (leaf 32281116758))) (.fork (.fork (leaf 33354858582) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 20872921212))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 23020404860)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 62 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 18859671678)) (.fork (leaf 19933413502) (.fork (leaf 20738719870) (leaf 22080897150)))) (.fork (.fork (leaf 23020421246) (leaf 25570558078)) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550))))) (.fork (.fork (.fork (leaf 28926001278) (leaf 29328654462)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩,⟨(endpointC h 62 0 19 0 (by decide)),⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4309253) (leaf 4342021))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487)))) (.fork (.fork (leaf 4309255) (leaf 4342023)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 4210959) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 64327134912533)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4227353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 17044242358287)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391242176757252106) (leaf 4374827)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4374829) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 32439284441139)))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 65424633258023) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687)))) (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106107234672697) (leaf 106107234672689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106107234672673) (leaf 106111529656383)) (.fork (leaf 106107234656313) (leaf 106107234656305))) (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623521) (.fork (leaf 106111529656377) (leaf 106107234557985))))) (.fork (.fork (.fork (leaf 106111529656369) (leaf 106111529656353)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 48933972287557) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 110507965620295) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 110507965751369) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 831958574674898568059919368208) (leaf 4309329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 50033618231379)) (.fork (leaf 63227757764691) (leaf 48934106603603))) (.fork (.fork (leaf 51132995624981) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 47834326425623)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4276569)) (.fork (leaf 67626206978075) (.fork (leaf 68725718556701) (leaf 69825364418591)))) (.fork (.fork (leaf 4366867) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4309351) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520)) (.fork (leaf 4309353) (.fork (leaf 61030076801067) (leaf 68726792478765)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 906244044492249402425136169038)) (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 4334095)))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 65428660183091) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 921101138278652443468940214324) (leaf 4276597)) (.fork (leaf 69827109511223) (.fork (leaf 69826975260759) (leaf 69826975260727)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))) (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084797) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4391293) (leaf 70927023825015)) (.fork (leaf 69827243728959) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4292991)) (.fork (leaf 70927023841345) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4292993) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 4596271) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4505989) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 84122371432583) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 980510172677204124230803816460) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (leaf 1000319631452557347465475424276)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421443301511)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 87421711769627) (leaf 102814874558491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4571549) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 4538783) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1039938548413022026771641434148) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4506021) (leaf 4555173))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)) (.fork (leaf 4555175) (.fork (leaf 102816082665643) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 1054795642494554958595752017962) (leaf 4407723)) (.fork (leaf 130303739125901) (.fork (leaf 95119232573485) (leaf 130303739076749)))) (.fork (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332071468)) (.fork (leaf 1059748006745675908585750626348) (.fork (leaf 1059748007188411278803332268076) (leaf 1059748007188411278803332268172)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 131403384971407) (.fork (leaf 131404458745999) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 4506031) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 102816619602099)))) (.fork (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4555189) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 106115288719513) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 138001394393243) (.fork (leaf 105015911276699) (leaf 105015911211163)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 139101174472891)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4522429) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 1104319288879598739917588643902) (leaf 4456895))) (.fork (.fork (leaf 4522431) (leaf 106115691421761)) (.fork (leaf 106115691388993) (.fork (leaf 106115691323457) (leaf 106115691192385))))) (.fork (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 106115288670273) (leaf 106115288539201)))) (.fork (.fork (leaf 106114751668289) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 112713432342661) (.fork (leaf 1119166712108040132263515553860) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 119311441666247) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4587975) (leaf 110514274377801))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128106594639945) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 1129071441495734758279361364104) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306960629957)))))) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4440525)) (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 1163737994057491022557568221270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136905372803273)))) (.fork (.fork (leaf 131407546245347) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 129207851638955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773255855) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 135805995344051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4424181) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 4522487) (.fork (leaf 136905775554793) (leaf 136905775554777)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136905641107641)))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204713140411) (leaf 140204713140347)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163867)) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4588029) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4456959) (leaf 4555263)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1204243) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1450033) (leaf 1466419)))) (.fork (.fork (leaf 1482805) (leaf 1499191)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1761367) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 111611906449451) (.fork (leaf 110512529023021) (leaf 111612040667181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000320127021) (leaf 138002199175241)) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 16912638076) (.fork (leaf 17046683667) (leaf 17046855806)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 117657945423896)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 117659287601196)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 117661166649416)) (.fork (leaf 138551887888456) (.fork (leaf 139651399532616) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 139651667968076) (.fork (leaf 138552290541646) (leaf 139651802185806)))) (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2433035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2482187) (leaf 2531339))) (.fork (.fork (leaf 2547723) (leaf 3121163)) (.fork (leaf 3121291) (.fork (leaf 3285003) (leaf 3285131))))) (.fork (.fork (.fork (leaf 3350667) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2301971)))))) (.fork (.fork (.fork (.fork (leaf 2302099) (leaf 2433043)) (.fork (leaf 2433171) (.fork (leaf 2482195) (leaf 2547731)))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2810003) (.fork (leaf 3121171) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3137683) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 4186259)) (.fork (leaf 19932577816) (leaf 20201013272))) (.fork (.fork (leaf 20335231000) (leaf 25569722392)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 27448770584))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712)))) (.fork (.fork (leaf 2301987) (leaf 2302115)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2482339)) (.fork (leaf 2531363) (.fork (leaf 2547747) (leaf 2629667)))) (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18858999852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932741676) (leaf 20872265772)) (.fork (leaf 21543354412) (leaf 22885531692))) (.fork (.fork (leaf 23019749420) (leaf 25569886252)) (.fork (leaf 25704103980) (.fork (leaf 26912063532) (leaf 27448934444))))) (.fork (.fork (.fork (leaf 29327982636) (leaf 30133289004)) (.fork (leaf 30670159916) (.fork (leaf 32280772652) (leaf 33354514476)))) (.fork (.fork (leaf 33891385388) (leaf 34294038572)) (.fork (leaf 18859016238) (.fork (leaf 19932758062) (leaf 20201193518)))))) (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (.fork (leaf 23019765806) (leaf 25569902638)))) (.fork (.fork (leaf 25704120366) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 27717386286) (leaf 28791128110))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 25569951796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 34294104116) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465987))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2547779) (.fork (leaf 2547907) (leaf 2629699)))) (.fork (.fork (leaf 2695235) (leaf 2793539)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027))))) (.fork (.fork (.fork (leaf 4137155) (leaf 4186307)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20201406536)))) (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 26912292936)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18859262028))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 20872527948)) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868)))) (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26912325708) (.fork (leaf 27449196620) (leaf 28925591628)))))) (.fork (.fork (.fork (.fork (leaf 29328244812) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34294300748)))) (.fork (.fork (leaf 19933020238) (leaf 20201455694)) (.fork (leaf 20738326606) (.fork (leaf 25570164814) (leaf 25704382542))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28791390286) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 19933085782) (leaf 25570230358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25704448086) (leaf 26912407638)) (.fork (leaf 27449278550) (leaf 32281116758))) (.fork (.fork (leaf 33354858582) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 20872921212))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 23020404860)) (.fork (leaf 25704759420) (.fork (leaf 26912718972) (leaf 27449589884)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 18859671678)) (.fork (leaf 19933413502) (.fork (leaf 20738719870) (leaf 22080897150)))) (.fork (.fork (leaf 23020421246) (leaf 25570558078)) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550))))) (.fork (.fork (.fork (leaf 28926001278) (leaf 29328654462)) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4021087984585618641893055467520,2795589178279578608743152335584827031729545696354209435652,4476666848432160529054062219279,40648345780556591932503439260586008,42512821916204311943080085215842330,147385978907,319035490701483669138864181300555681820,1785934792839017557938628384321845416169506,289792231345834419250932305739862642822,186104251976636276724574870493026586896,334986226650931676194744017943636218235,186104251976621769614325148383243932028,186104251976621770942652866670885540222,8544962707468415810656996104036705811391061899499353124599716416019254111031203190633581831623073,186104251976621770942905088043106734500,8544962707468415877366810215323630950807396176782419219473669530369146408071364106022122793570738,43242988661935772078342186262139316,1677031144361571386246610088516458673476022,8544962707468415810656994668298212861178778570741296869801682033581882076586253832643751555731901,32886730854116157514563312765433374896712696566208,70000534780966413731510690840218023004910809899895377439794930665292137668392616067863484673615303109,24016680694064608432169979330302406,41657524977320113908159717963498964063937754141130,265862476172014914599720371986606068171,22717160465125501428487556505539023,329669314529127008725412001644814012880,265862476033365626952860601650311074257,43162096766047774152942870219264466,186104251986539797038821883895201075667,145238757844,329669314667782341296265542130132849109,1393966071032167256493725532365818793759191,36997412993723310739679069849522649,206045106198705684327005547811048198618,319035490701483668991164112528150106588,139865002461,82955768286,2482854357028740152465352216615341684691423,265863855385792035113829416911774421474,79660492936459243168279190776369438369388167270890,45110475893359959425771834543509995,484807885930895959371387372,75976053230,320364637528022135548155769993375355376,139867361777,265862476152207873676006382408867254770,39187774546567062905682764205724147,265862476033365630199739766799394673141,45515906152365159449172146427662839,43650142401897039155247632450916856,146314007033,43812540278438790198256112732475898,3030615042274273091762011050491,143085310460,319035490701483669729178021450933604861,763346335146651764793902774622221625627686454771683839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 150332638737774928022706228376861961096321937711987062207848472783847525957730051111518324566535005569264000342686297914115043569613456299897982468581463101553045435637562234295137729541245422936843268561954648311774363900572469315091472071531665644548888686013973178930499030120372496451762597989285169790997359589878667483812219106106646636761366413662045509445158210911983722138247959695142018868641205157732218602133091533226654199192876259498509435928025115154499385904661531071560590229352628986488632223288276799154834213225645370694115228080505821934354122333069433459790728981437804724278945057290014091352969014914419339832846050212921702468524408082538986701253351970028151210008992246786976118228245621828655857369073379575381429413810281299171660184707109278390539498135709967668612283894225008203847024920073275799397335994815936869865894686997455221588772602824006083213429038990262314298115534574172892882792997849304381693578146356268850189401864440615864172800716754739687557172210533823601673714274017144469041403023932313766907634798368812640290301853703828666755296678012426366565680795304567112586605159713367645314574376135738792513093301712312670284135708308392227828947531222302704146688067554333047462178973218934298511387842466254797981012225537320993788674476861996284810059045861482864135527124553802651470342750810707017030407249946892286901382687145990188788778094835326812391976464472599879934177401075747449141289365873590254752955986352529801903097699818148440020584129502881185158196079920063643372744417479804227461638860683768608765292510415857637687613324008274877035456385647357877174057075088044561711101544287324583013287474950328029049298534683006332231745992141998843705666461241421856005529134535392022590158450313968705328174112955272864427235091165515672651332434860537624256458909513195546736831092954659556416439076056622417671869109255428152851646455550221763825643806651547930172435526915531312267283224904705714639048270480894447859232805123077169638439386622512625521015725840127075387514897516037598146195626978813033463243336231640530518352453065487182222614128720419070934049755968207796771079492563207522578303503359360917678443686921315521725997940740608745852882240615794688314985673022736289649714610583749223886448168328424956284544361533894726588948947395146363573241859529350303440771719239784074963940653105677980852082299882384383925779443564400999215126949483380168826977434456822940338791491401527532735092182316627692959108323981536310508774827524574912778123755889715982615450140504642122102535642517383667128688694958723089209775925556362565940054300450179293222143269227751729254826306600944528039062104827619540238232718603887911657188126416537014466908980337957411836337693025650911868312583540929578976068728438150407106674314416178548678860644777520066465010966354083942638264784781921487189059196266407071318612665320075491401724794408456836188317844731648037872436271565310807766688855978682120228245792759018)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [138791326208,41864161151126604925427148408230401,2482854357434467581172826530653520412283394,206045106198705684769727405580077437443,265862476152228425857607645678338052613,148458934790,145240330759,4318229862674610502618921439753,25150831705056463090072494893896203,42837716812101885105776616469959180,35375028240458303131217322478014998,319035490404370804974719485047160705570,265862476152228425414939831104837259821,21824764120479608110653888904106543,329669314647975301553143237041748185648,42918232394773811676058716882440764,2613538739826554216375616409903186559636035,284473939723086812436538625628543783492,7504900914806814300460388542821540422772087071077937915999708197818798643623689495182297441949283451656049229,22717160450618391629140803428029006,7504900914806814300460388542880848589539612326533329344958389802365383781306881775249026625566997661725332069,319035490404374431752070216153469817454,2177956703320487600371318663738645553877615,265862475864986437616253342092771201649,284475319283472636693415046357110362739,329669314529122173022133543128115188341,494487705428296436656476796,138793685635,4095602169809584986003048173976564131252162198899777372938542211220980700810202230213650659612746470478581380513584485001,1419776811216977804808952226859038144907350026181195420187484245820527834514031561025495035195745336807766236919180853851519006642826,1419779519067570676876273045470054216318946202188737954207784949322636516053164545327432649535088032970144513417223688175436911710859,173312929573678061142031389747298303765221039368924926402258557215117301390360497469500744404826035173914870094248297739938009740,95279790655091007364877752635315684475574741306000517700568467905339706077250574563943727042298750294553617974723421719677869487698877715085,10029417158916787571281164329257021894716413613627085460120,3050424501049698372594479272601,40242836246227191659959081829175963,30911897677449162782012993228083885,816262669177600886226581901632306190632388694752429163076148269747,4075428342637031012646361238695695727605514726161371616796507870724821684811416184059135380585618779019426643554114572980,145237709493,147386045112,146312434361,56226991077920275010244,11182284813075556605964545660575170697285347266140484145862,1611705573869967105698885752560502811300554,56226414581983599497939,253233592881157643555579135399588795096,34888270203713845317000629931152091,196739374185465904241131917391783138013,40242836246231619455138262181909214,186104251986504738042262934277343908575,196739374185465904240951760203689399009,196739374185455023465907422772567741154,146311647974,196739374185455022727911539234283033320,33103031866897103370584529874162410,148457951979,329669314529127012709926804134576001772,265862475865002155865607695309296112365,196739374185465904240951760208252801774,5457335503956978187579411599531705798583070045912256632992715554475052382835675007122081626418890652613351707583914808049,366235586137420311041233222234909585985959995292821066902913717817289489690959534968730460992276725491002008973373215080229999346,303082807254484882484119864774075093747,148459786996,319035490681676628510171989515533554421,5578378466992302027719532810719346980192275004951126485156652711812895240117714438120346252353897113461909668770137346807,26612502229794678671862617197515513,147387618043,149533528828,3228670945582637651057015198461,3070233959825051595825392325374,186107578291787098114609321638642324226,24502240267035117713557344344019716,148461097733,265862476112593792714022118791179670278,149534315271,2177956703320487600371319168152798935651080,2482854357028740152473763949927351749710601,303082807254484881893733980223261905675,24016036887874255726649669692134156,2700651024622608480868969384942470551835405,265862475864986438796935045798383063822,45516262685145530513867681840501520,329669314667782341296265610300122206993,367552312547652443674024111518112027413,1365027925357724397160820945371926855920017106687759130,265862476172045137892784690305381700379,265862475864986437616289366491743654685,147384472350,271180036964461581656358234543937557280,38944762012251852807179409755640609,150605435682,265862476152238097264218605906458841892,265862476152207871757418897952702206757,93547390278535246495350042754036640556483756430121,329669314667782341296265610300122207018,42837340469862738669863241236419376,43486615319706200879726026239841077,42514465986424384949759222901379894,5527943899060917094327815973196174525594134642076920541535181260864994364191732184358946731154677168728105787294218294076,5568291553406025041041189710258721586130536295089877158923160313310941983285745328025034939799679322344291774356292473663,44786056320496519528026326890844992,44137039022638146315806867187503937,44786076129954999769373179228656450,45434994447018386152554990564086597,138791064390,138790015816,138791195465,138791850826,138792375115,41944676733798531495709248820712268,41945152189828673927506035142103885,139864740687,139864937296,139866051409,42269195287456958222492404841288530,42269433000960491897992718200410963,42269670743487100654289191162680148,145236661077,145239282518,145237447511,145240068952,145236923225,145237578586,145237840731,145238627164,145239806813,5457335503956978187579411933336717169655431749304246461106217919084586030777209182943292366025923399899780309935588479838,43893531317140859200334999466349407,146310337376,146311123809,146311385954,146310599523,146312172389,146312368998,146312958823,5497683158302086134292785336594252859119471698925213250380694606921000001929688150788169835063892806229537694645988987752,5497683158302086134292785670399264230191833402317203078494196971530533649871222326609380574670925553515966296997662659433,44218049870799285927118155486925674,140938351467,140937827180,140939793261,140938744686,140938810223,140939924337,140940841842,42593713841115384949275560861864819,42594189297145527381072347183256436,142012093301,142012289910,142012224377,142013141882,142013404027,142014190461,142014387070,42918707850803954107855503203832703,143086883714,143087145859,43242750948432238402841872903017348,144159642501,144159708038,144159970183,43567269502090665129625028923593608,147384865673,147385389962,147385914251,147384341388,147385324429,5538030812647194081006159073656799919655873351938169867768673659366947621023701294454258043708894959845723681708063167374,44542568424457712653901311507501967,148457886608,148458607505,44867086978116139380684467528078227,149531693972,5618726121337409974432906547781894040728676657964083102544631764258842859211727581786434460998899267078095655832211526550,5618726121337409974432906881586905411801038361356072930658134128868376507153261757607645200605932014364524258183885198231,5659073775682517921146280284844441101265078310977039719932610816704790478305740725452522669643901420694281642894285706136,5659073775682517921146280618649452472337440014369029548046113181314324126247274901273733409250934167980710245245959377817,41864200768830801872999792976761754,42269848960903835281478738002482075,42918886068220688735045050043634588,43243404621879115461828206064210845,42188739131948003989034980151104414,41945350216704183943947613135672223,42594387324021037397513925176824736,42918905877679464124297081197400993,43243424431337890851080237217977250,42188679704785031652210304428807075,42513198258443458378993460449383332,10385237520852339916978208663147429,10385257331520041161886863639712678,119640904858163280901259622433476842407,115653220870808533282548192456005915560,135591640916524621905897586804971803561,114323992875023617409644385395188700074,42919856673668701439813268303713195,44866631331544772338139712624661420,44785739406633699313910045381366701,44217831937731452542039522345358254,146230333631768678063742263725543789487,45191407408165212963735842744898480,44137058832097216925039268753052593,44461577385755643651822424773628850,44786095939414070378605580794205107,45110614493072497105388736814781364,20771099043283620086169228716381109,20771099043283620086169229522375606,20771118853951321331077884498940855,170157898077591785017688683494341284792,170161792300235686138410081366589772729,170156843362579415745898352436516950970,170157411299761297377598508760310223803,170161630040958856925046689788579419068,170156843362579415745898348038470374333,59180650076475635110846,4378035750225340615240784010983397144559866061137759753492312881454467969374210786181779197509541978896551383103407494079,22718210241905592385379408646771648,36672854840491327065958419338990529,4075428342637031012646361238695695728334104489975511258220570112108573135777313637377300321439211821208944004014194922434,14280401111625964032904256090018755,4991683760158820860556136420292,4991683760158820886948710454213,4991683760158820886948711502790,4991683760158784831759117456327,4991683760158820886944415486920,4040897443361007893925282976713,4040897443361007893925283369930,4734189810298395324043813131211,3763492480381300689683561190348,40891873370475058129241213127889869,3684259481425906158219732587470,4318229862674610502622679536591,4318162162238362223233834030032,4318229862674610502622680060881,4318229862084260642467617575890,4040897443361007893924746105811,4040858754192879256252285457364,3783299521305050712456902415317,5051104882929962842485103203286,280485769175771769356346497237945357271,2990996125904086208418188563416,279156378920697935011847119112842122201,279156378920707606418404036146239771610,4892646137688395506226247963611,22717160450618391376939224295740380,3070233958939589854893708088285,3070233959825033570431766565854,3070233959825051595828613551071,3070166259093691435659924542432,3387146614605033934805225116641,3387146614605051960198850876386,3387117599499919468166973690851,3387146614605051960202072101860,2773092081736095763897082188773,2773092081736095763897082581990,264533085590115235525574396691014423527,2773092081736095763896545317864,2773053392567967126224084669417,3050424501049698372590720652266,3050356800613450093205633242091,3050424501049698372594478748652,2614616409171798506208734876653,2674044785497858175912212894702,3070233959825051595828614075375,3387146614605051960202073674736,263203695315244031959065851200922850289,3565412400770423373424914338802,3624840776211147409582807520243,198068764460375793728781835811732689908,304412197529351250052039954364388152309,304412197529348832200400725106038739958,4258801485462944976797293810679,3882421773158037992859834127352,4971874301383395579727426819065,3406956073380423191234962265082,4714380351523042100809141457915,2654235326722504952678078092284,22717160450618391629160596516934653,301753417108369114557421737496029631486,5031297842006212819711761978367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 620640503626947419106089398868135679647325916225934078274474242896573531701558786299540418444698235099370678724341765777465043703045605621537847328200858818107218580421468017348718131637087773233235405769324859152348517241704368966612118716638160250512083537446409735354500044706570247728263609165167628160384768803488036764423118430560124161275188557975778326191761743832688056183521148631907964502332279120150716772239465029493489241926468681759815886433563127411502595542074998308282811281324643698753785555260792811647510902547739058866280649679419619244407718760388628869015014727949681562269775734730318540202726197530229764178645350751066077218244166069566381664019604401299820668107227781761792026471280212749582819241147365230070597812359065681052263847823623002119813553931384241370405926825478740976953912180483541156455258382880538563813847265876035110294023006027370663540822391967433097054755190648680006598116229491064117780425537874273230534723589778084048157682344068175598712718393315114782444804224331511250913713364368049726678230442782262961689248629897516426627968405250919752814506058450102809472831663566979907147724468825098413698770389501989343679598885713044398013337360574852542058130905702232252243117997616497427609661587860586505129997511912784847839710927698073438290812483585309843751574352116140429489372593613047709440598570214128128695147482587596906588791184611946190887890027045840628550867805530481985688747842157143812799231518232178864973933785987886695142338573196943911732582943159197151312626911468305051114131970083022355919567538831126226366203461843728964693139619260046219533357126254797485582021281207087716776803563435756847235860054236900094760317676590243596416300563354271983339211520065162438961783629565470726633772913649130268144244529497610645772457805988105029186002831367392017767333174347919574750377192412294040123706359109036843725195616963374504657700783283282233403206131174145864194821002573528107134641435874865601009573979175773218709349639530892014180207131180724969644279592004374635482086987506677895786886361584208668886052709752708018369074662246519622955345306006318531321659407264997620618355117526787995850338941189303190240363857180915013278855101035010427878891381171717213490288647685049335615480753231105980277155321268101103590626615355943904972946111050671293626312411837645637999755105896613764845648351358023832438538923970968055987705899143571416027974145203331210615916519940267943739406515931149782813878063680850071157094681849123526404930618128845525182604382416996117451969136993004864140529841518774031563047749832946513527547784588307997614148181599357569173942959864515162670060704418877735795527509171842722616937489118583966885905372234914613482995105646376047611285742943111111077250629316197412091324938720206925100156092624032528853953255309107950595216186668333694154973943034924628754478225777069695838490513455967988866569910911867192601112899846479976417645250138619644610424073022519311342051285834428625854914225498428062544188389134708137653982999755956609717626728565147136621931700131195548026327378155671161334311288864887022526770960596258338457315291152431334349547243272203060379935797248681415934960412751374629164002490836957804567002985436882832302359154156260532350901951546207445114459931692806560354681859472162826672746831387370150462868060676062441325669777929907111436685292929446508595364746661140796660951170904247575240438910866443866948040163324031215284720436701800910057786279861722764945119236754121646651090165537091728765634096119040560151553120039062589806384011445633157414651162490729778816329196120518129859945076218311038610606762923298148674653708846868242646806768274454452802711638706955825826106981953817052405570047034385380011876497941673582076630729974655416022054514794001539461642045002319611997064351610991433513018662399190715035001476179512594676342959713306294815307432631899943956285957658534091143121895953984338572003270796795133704488808792038867800718559740721831185143485802877163220058565469361447212874675086820838307183108181298957298837555853990655874556125190797172558343525167459419485271300795271442)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4258801487528998338446389351425,2990938095398691344568707126274,283144549279838837827711850011837142019,32453915531416555043027916178330628,35375028240459041073037864898008069,25151445760794124894372229282468870,34725991123470780792301148217676807,329669314529122173022133580511510533128,24016036887874255870778056203441161,33103031856013376667035917302731786,24016036887874255690620872673104907,204710766916872914965866744562869474316,22717160465124173298943046436787213,2177967337144513300820040288722706841998350,329669314529127008725412039028209357839,265862476152228425414939831104837260304,186104251986515618374639465939916264465,166629385419644090801189083922766481670329281549330,32129357338286624995003155664180244,32291636424574613711617968346076181,303082807254484881893175529471421453334,186107578301717215092612227212362650647,199398154735203475227950520508493468699,35375028234414411902907121228452892,35374939035030409237403622839522334,2177945402285968901788788544664274152723487,271180605188872149213038052640083809312,5527943899060917094327815973196174525897787825939115504079281579418260737549890193182840098294919802613080929080199713826,206045998535569964918463532534218822691,25151356598886822672937838188794917,33103031893493618976058963810030632,34888270207340622775844516380742698,307071221468006483743758749000073155628,16876708003264511321536722106848303,41216391921714895419078755432961072,11630811637489564970401357114405957896687504051586971128568250705416490545358094831521505596724718964600871843212663724548804113506341937,329669314647975300667699521503689708595,13630809339458528983141885960885302,41378651200962255659681161739211834,25151356602513600131865297724052541,199398154735197429860928588432487322687,40891873363221060489675871934518336,2795589178279533827553755881728940350952673999460558279745,612000891865330904996618712383262711509106442732754577989507246420690782675370608967671757664419574854053477706994757,11330123519617044201834305408301704567724250184,11330123519617449889640459698842352309521945673,15659525655501925509137795014300749,914752118261376951810047260848472094676052,35569628373830396744790,780530556389898970324597854467780754350628201351405265933952285835242682208108195607472536496879601468361062125136683528028759727877145690739803,2941483366530176263968804377693,372869223916712185379254196086609286238,24016036887874255870778056202523743,1536580894217586740222280838425355602285061779990460461899031247064744032028631863281751377507928636014822781941773974785248721676946272147313765,1312287663223662235514903858690542237127792,4267079700776293759534886356186567512759221282030036420047333507319597619562287268972479471391327120935865089252726510705,173312599025509985938409316761484989672834351024263075797893675594270350371595231685016259079489267674176794697702641348879946869,41378651200962698327495735240266870,307070978079091239922614695359291004024,201340142753908945366023270623302642663828014149150153055266541670050454182857704808928174451489774325757005805126786276204816816553228080253,32291804823107943934244923040175230,7224068506856297599,34238985495089327314007140776121472,4991683760158568623784039453828,173312599025509985938409303323016536581561671599196042948114667860383107053986546809365465061261910816818913643776518487034401926,32535520577498810541148374779827336,170159439827955186681205761056139121801,36835133924361464179372770690438282,175755920610967310222256269048404811150533945988239,33103358710874244301639474783458448,40891873363220617767842298336122002,34076706411219190236621586443637907,3005544021489071280474716045484188733641878,24016036887874255834744861137048728,167497332467755364138630339294851765402,41216391921714747845126165756548251,271180037271510610083430685961946895516,30912175072736603231053363565302943,503645374825246087162851352107867773545137159738974599652649439559015047803753279786282525463486056841835250733651105,14604998903112259715620237341889699,2177964679743216948405753035524182314063012,1611696933888469919870675388316972138894501,562748384119837805981269912258083194252756768644672769654571879665383630460999095703403924845813430303045192719111335,40891873368057206489992157663499432,36835302298715835594094147522368684,34076706411218009645000869032334509,303084186705935610504063659309661426862,40891873363220765539929082092590255,149091008780065036875210723805539438836380535887024,35375028234414411902907124987073713,264537061606031335744268153004509729972,780531300763651855663295595854500607068522441059366361567676279916673773825793729908268840235624535377343238087662566004612742127626201587619001,24989077518643758166356126262236346,82956293307,41216391921714895509150751201825980,24086198773169456514959445136478316150351828160,89210384372021565042547487312595055478260392431655836930624158858385234058748127210371558960323117440436556783363166044345909577266384525072639769810114,346269247864191388985578384743951602884,871577492225659059372849992903,780530556389904517017828700006101869278550161172543052712561321335797879048816505651728677243746031863539500566846869995203234994821141375325384,24502240267034084713908012895900875,40242836246230734011422724123432140,102284039374,534428192166179274321384766965746721748026906207009646781437961843949185719855108184379789256915808514718953231193295,4318229862674610502584825976017,1419776811216977804808952226859038145007494791833933692052249064196741119504007911773019204007045132863858865338891111124638686614739,34076755928820761651832582408606932,301051014189934442263745749,22717170368644487329783666496935127,6277679483068643312983147776384533787120020735847868404953,119644637841643720801884393238174110939,19311102275136391848334428920026332,206039913505679739674562059976401786079,5457335504558241802669701753356939917526015516361756298535740671501113785690255941744765585438538421098548624469113541858,196741565438495168950199081530099504355,44715231907040337171687,95279699800250470414016433969839698475007947100830431785810932719064808497339560389203311268417411074107922879408220936405627795873674138859,40891873368057206742193734380328172,8825956117617095491148221378515542500670800646950644773902452368618443407289393414616267067410298690313753838,3039115420594928612726141452203068155490076649567629546275334041410314973260053452755273995731683271341174484368588328681912192308466,592299888767133665390479192332692852869322202690536707805984578413728104964244375928591489323288830374804043929326835,21743495796511498496151558281073908,329669314529122173022097551713954698486,1419776811216977804808050386507252992747591681014321570322553125330183358801477011911516971030224368579866838971622418830265497523448,11630811637489978130381850719148499777552903029953274904947358260779221720694395377702297878967593924582624414126550861596666745032119546,4004819947533092105897957065280011619272610537445818407025469666420938095451201835142906115198813122430656173349244343547,33103358710874244175527688758629629,5568291553706675205536428877109090817612070101256098109502501203232053293978056977868279511943853273548821882796297524479,5568291554007288656131479530299314693764427869541515512054241304622781642004938402937776558725345530113810923750166729985,265862476033328148629048984453708780803,5457335504558278503129234863606794607595630362078385702104980208873721023618502884859939243487446444290917707082381759749,2613538739339776394350457057030856751715591,1419776811216977804808350999957848043467511129403360462344475000475507659248931828051944391833932190935553430962785892680420118598921,1419776811216977804808050386507252992747591681014321570322553125370629861222166767492433682422974567077633137179446560317072516158730,1219528307076118779221430299887450804864956017315110948119124520836312675992676418786768205601536105778967575337200782831427210894327987843470605,265862476172014914599720371987679810830,5527943899060917094327815973196174525897728540389425998187224711073936289341069318950691290326131600330068877557824066832,25151445760794124894372229282567441,4040896234435188279295571399955,173312599025509985938519409174541997493592667163473914488235597971591472911657200047940013315303504494956147146220301223983158549,217629079582164985074947350,218009618266481635195227166917913646359,34076706411218009645000873595737368,3783414369405650202001242264857,348278099692785807195385091746758464795,380176407275923842260080016913644009504578146004178207,319035490404372015228848794768568751392,30830530399283615123786943664919841,30992779772592809514175487809623330,3211666669366701461346791100682493295813825829,30992789678529794556580457820689703,4549820300882783025811615125787954563738866987,30830530399283615249887734573733164,227305614386365374835544676479433086253,22123733203013410323652667974283024221657109806,11419359164859772635741022579474152384140940592,1393962083753669612098404428772832206132533,3111206186484693881504310874490941461665897365423410963062442859358326395658990454635171755358902466113972001016619518036091357730108,41378651200962255317374604710221118,35374939030194263183035345489990976,30992789678529794556580458625996097,89210384372021565042547487312595055478260392431655836930490647444932349462452560816595684752451019578677535537231928974692932787437817419638367412393283,337644682622688424010962953846663058756,40891873363220765341790485939492165,353595011656118440685056017081438377287,32453915510862602247805088911627593,329669314529118549048597859022709200202,2613538739664294948008883855871606810219853,11240909647793338245559957897831933917141210446,40891873368057206742228921168336207,319035490701483669138738078311966053712,3763633938869511260075741549908,319035490404374433523083748017005663573,25151356598886822673028008880936278,329668097554839023298310763905669403991,329669314647975301553143237041748186456,3248595259542446341710177146205,184166245466987527707668448957139101836551691113822,5568291554007288656131479530278944334001120062147386996352683065727469738198792086826508159212294343543060088889817535840,6154876281482291610777537947851024582776945037676667802978,11630811637489564970405051052468517406048242369338842778363819599290745818648017223316621226944145711306724902039288470834514358651950436,4991683760158784831759115326821,329669314647975301110421315500776101224,41216391921714895509150747980109161,24502408681282565147809607997396330,6154882267793176535007180240763900692871737602283646588268,40891873368057206490020751139935597,24988770503469386293985801596605806,111667484381005773155160754756822242671,4388122663811617599675007901179220065440787944460896100324773029266974124785860875791954836933366329070851652790622721392,319035490681676628510171963126449182070,11630811637489564970401357114405957896687504080105973638242008246919105587822086896529216507873802328158822367049098389582288861909849463,25151356598886822673008210959635832,35375028240459041073037861139912057,148868201547377780666678498477776367700451141166891791967776190578147292035179826342070091436114931128819236675862129116051660964455942034814,5546276057922817645541352936834,40891873363221060705868451164198303,319035490701512684686700505707836347811,102052336142539954041908563716643762164408726757334972428719525,5387822153402547616185897653670,13381427246661046599890727343909485176045311399,2177966009133472012568690941952080027850169,38483127579149730909887131157545584587446099168913893777796168553005426302923933218082748853954355223358414624200,2177945404801146180400909287307710673982921,40242836246230734011422724123497930,265863855385792035113829144199872943565,1176144145509725456322221967743816121652689,11630822729522762501704830904625699668491766747610009979173051493765665796131119860362166178524118652206199967567466429783715939172324818,9266307851887189221377498990413543193303741124870954749660069425780732599498382497765710629607442822132241876,173312599025509985938409287643709549165745624971095464581377474899733157182485579987276367781576787324154591115394399788561700309,5527943899662180709418105793236767633228026216528558894666262252176834022910925259271688350080343376497624936688092550615,3387146614605033941402294883801,319035490404374432932787937660447495642,21410109355329904154667650086214836605829977563,4516266421989107334582192281054,265863855385792035113829408083469047263,319035490404372015081148708399950599648,780531300763651854309452951604403874069274432506303372470686061204855835116906983413986897809745345330064692133137312423238997281045836862690785,4075428342637031012646361238695695727605581423309729332362755201650198314736443507843767664846363267553983315888518043106,284473939554712459688581445123095008739,269415772397458143863466829732639541073837354066744805,30921036976043626126387419532758997561367317610160352378521168565426558439,22717170368644487167647482841929192,170160738060645488230043681693063648745,24989077512599129068274180000224747,2853011780385303424781479387309118018885100,1197407569992621785689112292567490223501408153194993134,25151356598886822673008211764942319,1132595977262990942956325799690186665760240,284473939554712459688689584290710033905,2482843722555667437553718684073982937011698,22481525140071895740653487726803274565191079414,11630811637489482207266761771047563925116304730179957572669570005568494880506038227838512193772443919879590458013468007093706079044998648,11630811637489482227440588943638233260205893836429886484728430304307271754164130641031749916714710015593843231609939737859528132887942650,25151356629110853625134670737610235,40891873370475058129219214572819964,305891440483398579438163453,10190167798787788542190379569953092917803731043934522771888532572586480024581324437487231907474602337360901963846946970164764763535283261356875290111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 38690511854216966404845415197168512916978559990384626259207505847887212347624479997193926009926241047845525391634502793621621677909447367704111294626807623367850304988620426488762394725769895879876012840846971954031042815685193701722657928447010323875978452636900157157398432859662458203937930564152212911155217230625889075011595176312830397725527414854333733939098108403025262183556733177364787099548018366170223254905951976016291290118544845083670434416213831305882853671113145110843358882107808813122836773853205500987919584409901483361831393500405798814982416254348702307580008578191865318145208856332891709835658043016900178641040254608204056923857684191442417893250732478676221178602070133404314016843688532039015813216877290626601967296262896772865709956676600652015464454784572445000630676418505619090566149397216111510127971182281434440743740685331854671544437642587997387152661049978314788631649050760998232526611558218533390083744930932422602988591638859643164152289984843055732304987308666363658620629877011041100133222056688388707798954078428659070902807847188092835528459470901742862273176806720797669685539258398862343447130958082495231094991124515878986660085854248086043611336817490375156306731930145054692718059591161666141020525343775560805202305337039504265416386245759282308736181467427371174996786126161579950385424036886020771702784986462817000665274831504179280373900367973809837612506366246203244281891311929464168747665172437203074252167018505330887221803634387460643034363362753462206944129950713310772049901508631680843022177925924096353469902783739934074266086733670652838808450100825905843874034973430807520740755726242730826546806141859405964144021707227287507626988093164663040731352739653682506884987506391029338078077150435143349757774201901379594220919500059158894588623474817580309113611109891873692092524719368737776486422753808193626801721148093122656551816113278950806604865900095786687814865090711970914720710750339230663551656824684570724173558676598031472784177785566715451684470975959494894779020828967486458458272302837838117566288301580290208033786393805002700525463208476549473798909174148325895409502359988752937607318812913641618878458620729357069577159019175314572330559442508003512298774971617753198111802310074522458452210968089479760098172375098117735368429085933816631083341511800094033544835763688972995788028144224578781817960302897452322379534647605951044699783092696069840920773058999922997094502847506242127100879631462609416275371028721572380462796384103360128785864700626109137310751712449302622367368795843196952733622073264515625513821707451986537453313172640645867026969939569547620061408135741184055622046035483783121877297627841306892131911667181404620283780951470926000094927549885657354010882138335302308759424512539786700554325235102360146494978471071583969896290303519456260212906700155769019284990167819299105836864444641206707564696077587222564772391944971975848044212808167698931151406529542172552437909163267802704292276092867520558549541988078815549451080148592941093860351875631457056579181117868192682131294778065650754812937257764777484063883849581760622927688399818478231830800806012539238059860818322596752240378897724754658496704788855484507874451640754060286892624180135435149550794989739980232014419112889163845995609496602679560459603196885518969163596230093944658040766964836228626962346905236480683674697594895974164184575005623503317744181855322925714370787434111276417200624967138550882286856262754591938152238478784330018296373850524499759918331957012812763401126039087015152281689518685888424093742822093918209789111193482255835225974394277097208127944299705429329999685531036543758406747276794192699104963325976307185556077504340650910898587097326458623923742438666948631426142235801012149880938400285901564653542085282461830824042872669601956485558378195893201012246)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [303082807254493345407687254275701085696,5278682721249705440292372747777,284473939723092858836524129850534270467,41378651200962255659681165497800196,41378651200962255659665772335011333,343611360027678467343618696126251767303,329668097525124832036209916869822912008,258735806003590779152078347,21807424400651208326915116161023715788140976836504185677827180642972750022513172979095696733341572446869826431866384929859204801187911188,2700651025758472944734711158074510035916310,4040937340422406845862823630360,19808762087662383660277174067794647405317513664297967527925939992329718470073478420987885692857810221688458429205605755716247618349798939,1419778842146258635660956001559837985251074288735105095388635599720357563767174372994621431868710486152720720129430610298726625941021,329669314647975300667699495114605336105,2613538739339776391932605417801598402303532,1419776811216977808504243380245866773677969693615371010009740898477825086257668398305000332067170718314054243650512526050771393943098,22123733199026213203296363321902830189184849468,186107578707761549158988788058116888139,41216391921714895509161746318104149,38944762012252443229196128323901020,4318240752009160271838340322910,38483127579149730976689688965458765776456239551019655887344491424269010300529085191021704314655658852669534082693,1419776811216977804809703870604816039094217696161234871555461102748497691584544383557105182128148555446872738059184069658169743349382,319035490404374432932787937660447495815,45892435901463511964565920120946649373209154928496230146043426800692874423138992300939140938447735924869427740874385788285371390168213823608699991289862883238844043,319035490404374432932787937658300012172,4318240752009160271842098419341,41216391921715633288841703815026318,4991683760158784831758849021584,265862476172014912385840847372339910289,2700651025596213663069794480195618307839635,369545018587740310148280724233217185429,40891873363220765341737707232859802,2700651025758472939899007879615993337091740,33103031876568657501454156169385629,19808595727480736411389295405318673931156261529377762919646692959419259645228697838845998937450305111734574563223279599249637199075972767,3070244843846939071816460441271,13738783635578583152511830115040453282079446715,27747594209408632025608978745202376,5458375943586420570,359067793765890657222760286,21905774882800077508576728058009439,198068764460375793728781835816296093537,304412197618497440433306697062836148066,304412197618497440138158791883483322211,26449272401930184010181749831210852,283144549685900095822527267163457525605,4258822046794509613990517610342,3050424501787514074752730404711,265865153628384650559599407672355755880,22717160465125501464516353524504425,265863855385806544732926400639751690090,22717170344465823363538493326464875,5467047890685610293948526237548,5159816296010221388152397010797,5278658539781617894542712936302,5120204632899912386988392814447,5199432795414176724581936764784,5278660957928441062175480715121,5467050308832397432784811923314,5516529224629542598112285497203,5149915193842761513585971795828,5239046876671308893378708739957,5556140887739887628072771786614,5397684562711358952885683885943,5239104915737452358443287648120,5476883707463961467058070394745,5110298694438806177156432041850,5467009204911340248280034842492,33103031893494947573977835125315453,33103031893494947519934639596869502,21156323123231199455372231049985960653422161990266488744860067820360976802272961959053741589001367623576015205059939207845759,21156323123231199455385670065251708678417073628353749327177197016811309143589120206480957682240410204237557251998130110568320,329669314647975301110421352884171446145,143572283387417658242458734096752777090,24989077518644348462157684579407747,111664076936203241040031828792402253700,265862476172035466338653820683649816453,2700651025596213670323349397883393356076935,21156323123231199455372227495570013325896682735729426828781423459051344324110801697438728331317721919916334394400895712466824,2700651024622608488119720379507838824224649,149091008780065037605456717042326952270141921433482,32887667528986589827083353238847600211146114701195,95279608934313838159277121567296028212407409792904595467594042480220815860513484073580565109563420453683757394792604005506994650845997537164,95279608934313839150951886531561174423631647544973585539930999131379328278472128788217406366181459595464280456652578895421147296569223124878,148868201547377780666678503404229834578241701332411004409072817484901449706137257750824531065564387550423015396773452101932548105485435377551,9119523940463824644634406453114209629092760965564184757740863740059969535428719470049229442208394778192746386,7504900914806814300460388542821540422771979213189714846629601197131575830662426165167936380818866294858291091,8385604383347001760918943766617541808037860169030334798144835311456154215080404331466823505213154558495266708,24826798475877689233681513030195093,40891873370475058129219216988739478,45284916421107032836733468452423114680085194706774106905583875932322511425100530542125091450443794653781729504360917951944599,46359132370391186810030328093879537954740657852013338114619901228531939291512552950750561050857339797982738386971376910178200,12457560564274896733631416469316865498585049652990963619737,56245038603079082110803134756218856797307037154313600128620442,460759356236423840652011501249412505361690904498838180990436874139,24016036961624486269438030772443036,315253781128394597528140453855977387962409888350645976044873350034061158710948572674160268962588217092794412911663022,42918252224787425195887812453504943,27747505066844438047974196712282032,2613538737392645261733671389052576612751288,319035490404370806155329021205692815289,173312599025514913594623609553817396553663218758611910418731391540209414278772009100510092233060889018477985197916209836921558972,156864563414616849417540909360454440895,271180442929595319999638632265054623692,1243970556218075532471771824754045082414534398151188962807038732331112421429417420701196906901673026843076957771805469944962113353050733662017491,51428123552058459694903423470858499816696704709604403238606805,21410109336720468814860066535697079103037413335,173312599025516144907133762509789759731658731472213936827942715435772336420417717963116461690787633285274122644618921730835060713,28796522293413404901238350351978986227284701083811101925956324926899319545104527348115181380698973022706099581020904827327371370661046362499978198615324393738442751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 168283982415706246267449734274676752037808561283038090266338846494145152622325639023583188439617282738392412778292510025556088394844299946494829748818259618979712148805577743000559632855149657079716581068531473381736656898892900601459264390283536433125757204194951147905204339131172816340538340791521711195298445011863056951174357691603384937828166635012659837241461787635522407338660715016917151556095759204181948274292272743035954317730663039907051537939057044626811388867747982308243676781719759592443009051360203029544850829232292895594867653490979436837461613831429978737339043870348306729714345865194686972896880570232520763009780404489504749418643991538858040683211452683116606513832294440546609110895641534041107037556460996333268388125330533646558311958149180616860816653424023890032894745675047114513912787888003356910135396078471298179546833396385668587288818148629714122479241627983448536619841740828973295701206669936377598757612736077042446315870372271709667928735381011012424290828283087323621328487162439562430319331138939080259209073381320802980187743159200928676863296361149337493247793581392340075703968223591997150089086257098511955575636033010409441826552728130195781176912686716947022694100853046341129931964125106693247169636706959924951549955910176360947587015704331394114343325899390105952501989189491131669561824613698071828194634512763420715644608115453446911004654739362800356772186249269497598178856754273675928755060605683777665138165307825604825645426557636293513360889999414734494315489806187300093870024402550119552962249266842940843978438230037327531807605480406102672097206085614814866141736622583194663193115696614006191057282119948394430893688562041583820669803347875708421014402423010930349553497856096782148763085710197612504417827941095988743619240560172126267296529484557723777155513310497636051773112921826688196782142306439654669380979422100261751290360070729662421975274706773217092513429941458830920929337200412535792617329263145255794077866421831904246603739319041500930913391855363364776822950465269260480701646459363404487756694200042692516716801553899453709904429226562187258356546642086740291779854546350477796451563058492185424514673872897233502760402528027336566503338199772804848263157821964187731588171317239954915277059046073667482588146469674193277243032081873404786650460728470995676948383082020047239832613063541704304565369607400236847101000421869156159973320532368798803769140070140405774366898331173253219914217899837432739953787056774226958388889335441312467722694644517333617880405598171814885661710074528848524969460210363755959421802744642238768085638392784234125424611623942324454358836732564425176557844235980561593081763917493348611418457693333767174307886668365998579530592657144141781869674984690583892417422448959318522130206679143747842401872247794378473635711822565558153461257512177421914378775103859007925763912898186431233190769108191980063139522240125179343834195739341864427507523067433955861549467381767664046310163939210334397993318949518023792756453906084557732743189773927122616192064396897431757755929718209892138443232851840061276028244195409144032314129943634470323902239494587066372333015602517659274908193044433295736664976760922576769428396641130335995950627069058624567624573164257609936318974657542)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [186107578291811276926149517202466019445,40891873363221060687834253123819645,2582558975003808531751255640545583284984896790480706974119763426273701930855944864383332490302536304936914798636412541318,24826887625700455607336920120662407,45600675622578395650443,4734152332860045432391905286540,170160738040838447601477592896631085453,3783433726238307566279163058574,1611692946529159575106512112504721134328207,1611688954544192130869665399950383195101584,303082807343625028236234634068438030738,319035490404365969271441000140303767955,25151445760794124876340239392348567,2079921483411974787832660512168465969584536,138253992081591165146577461233609873817,265865153460006666459553312499080632730,40891873363220765503867293818198427,3070233960267755421604531345820,2700651024622598551958261356889265218787742,329669314529122173022133543128115190175,22717170354137377746609695533275553,206035613357534316240340324753200585124,319035490642062548138609643643456199077,35375028240459041000980267101985190,319035490642062548138483527460727036327,348268039597815355338288729511734614440,36835223056044292726752563427383721,2177964679743216948405753035524183924677034,319035490642062547105465841740537665964,41216391921714895419089750548453806,5457335503956978187579411599560224801092743803453759248035179546540060093746824090485639576942727087278385192332318316979,168167544658351729822843559086473779646,11419370053895514105774271259461107429263415796,4040937340422406845863360502262,231612120100754170908253913306866236652179161484552842632154967418704535788024,2613538739664294940755328938183831761983993,11419359154224650595232551680321974793145817596,12163321420428735297595449304542128126054697140487539661311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 865273373383546368444878856657646368828109543041966635421885951701727492711852931444866036747030148862091065681496491345389993598271796695877664664486524581279256347517773390491781884583374540458630332626296644180026543487427658156455198733463274972962549246512565747258419981463439126889141234329966399862119155951608327553125769013090963791783875516665420858410515634073331642571105680157845467160364260600236225489571229995616246622331428884625628472379892278627231317800148896963673533859518528269721024483622855171623170445940412658760693767896783161001620532134427531079114424555123339466257431991662954816156018794162292963279699539970996542302905177742084609310030874360682654605657924603708336660376501908181468110232646887784650278428393472774899585628098313083368020749751285198709190323505871518191044497122857371047668174717685640817261740444791491633951010566272313345535439773747425764800505111696343506157204697755606050814847195034924324096881452571000500867843568474563274036840035244769977283415325963081459420123109234757653758919035992120222504949610336411680118711153505634799072376177394995144104826902830803682917849215672855185137744608992769594221569327551006347566660584722935419109514334654064488092683317929110399327419707921817179027277356093382072145772018178330232532972968390456709578446742441324444573151434820310160643585321820832224951695586013803860807120642542939009980078818904182813697925557301243178398463762427181524297591965978104188249076659977448198418844242521873552438813510471664984146697780036389797061875702088421430942748764169353669880196659962636036339935124301179006744181269993102714549896504671577960534753249975654734849206350808347617998078649843475940928794698496897872505118549108869230559087455397541420273751755031953140759715455614628269500171565223698008739178034931407195383429077574323136117779149808913339369129795947133336551421411188268762600709320280820805942235868177313431364853825258651883080222597968567420391958939427339449948404353951368054930827870328572560639119226741171391614043462037807779850853649716053554038299751878495670092397613422716759804873598786732061701662976555789821366271662122035730526914125058638291010868864881328859697909626718279897313711799759517296218391468984822771359521514300995537283638863481398726380575113201060889294345226375411939465687634719781084846626653927888074510825941487928689681876054549822923228832917945971941078948071813289547509980745592059380905111627653894182383803930640596272437944308472593991382065228868588204803531554281955130751108093428072502754931846081163663074052333547383736376855978499624780142652596116289361383189339591363897141940221762659934510902240702957685765815820098437045562828388052550882654888031218987894166092332965278945801462442510908739971941526996004261614722674020320955496729017711396245009832567407850521590329994383530883845752512701695539568433962159153218061580)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [780530556389898970324845750456077097575235169591917555073887937591354287665339938905700438668593218223045508079051576759846606432386529450105371,628638988460979173249864023317772475993859972429667753137308703296,22123733203013410323652672549814252601782344257,30992779772591628634309001083591234,186107578301714797240432559398437689976,460780046495515937448811467706386234152558466625567563798007618209,2613538737392575932254587519736114725264135,38483127579149730976689690955662478265634069737764815651313733511491855902880274984403881046494768278268243188514,2177954044864535649456533536978813642349347,348265037206904216298512341443082001189,112120022426760805100239000637809184644554915581803594792299872719847555774775216762128618478730676988953164205303272000214745114041405038715686367632169,27586503679749123269300707125238570,218009618108021682651369884899482966829,351586159847331052477193612985072982831,225985959915699185630443360807448386352,25151356629111296328960446655404849,159321341987863611306838054359840561631924456626994,319035490681676628362598036925857143603,35374939074924961284736969582943029,168832402253072904805204450328117484344,39748572682488700820511177201069607755966472188003793450126496210994876169478343159009585484841541313412262858719599286917952,3030625928657181679599436798785,329669314667782341296265579513528195906,24989166674506431271601809581022019,32129525736819955217630110358281028,329669314529122173022133580511510534981,15821943407998981019503366682975046,329669314529127012709926773347981990728,3990348574405391206678052089638221838754018057144171699816081957952334,3039019297355438596083880538621949719072910565890795978025492505996083546481230699460416391674602278597692479618489827799370312031055,24895646083935752979119149372391012098371877035550381673037651822737917583069214533062811507381272225950503077598790525982288424346950480,1663775129071514425734039415534044086744756643714500151125245902564008862421091691451166633600858634439413583426853146335772512721753,16226957768730665740421124818312028,1393958760278071587540804192416955302026082,1393965406418169356781791440947541104401252,2582563900555343346925971861918010129182576616576666625574992373833801028508619656427105858703658570047215997436490259306,1663775129071514425733287845182460828496257559554426939074170291574229476082731594484786514697632452794257757441340154678767524092779,1393956765705792285916166090020657012939633,2613538739664493036551565748306027259894642,41468604950067456088947,181237622322856623707940492626991230416523419327349,181237622382752303759157644861475349256246252739447,11770763109538004475428670007440092314862506571931815779195,2700734102589339135555670796904127312370557,319035490404372014933574755810274188159,149555026402185488368925382456721808256,21156323123231199492106286207349418261146768669066646958318262384850024335476154883040897845301017556522322470545811583376260,751327671079381300143742187551609514912241527158020997,11770763109538093678408134901956680582491259438317898832775,38782482925963864054533617403927433,383165542741449534703494916543023989431546056927091595,21156323123231199492106286207349418261146768669066646958318262384850024335476154883040897845301017556522322326406432909532044,2783027041501647588781717527438,8239677858657891761725852597291989975598384179374918474642,11419364609378130148586925633431903458679069591,337644682622688424011053025839210470296,305742967216069981009046641445880339354,24016036961629357074582212615379867,22123733193708083948724411083064852872227658656,350926576738760529049529517756816300963,2613565989081597437100922408148012393503653,375980947594694902639860648,1682412520169760777466297363884065855478699,111694650966096203702588197152141438696898802048342889495337901,5568291554007288656131479530299314693764450113384108275227272516205518948153669061009435792240417605445942523525704293302,3061200655238953283035711290717311705719116826208966069897061031839589873168489733854620579218822768832045550217768214505254356622263,1419776811216977804809403147057328441948863327763686403066356515226097785754877997654354062261516955622954745474892388619017353534392,1393956765705851745731500336175561493388218,199398154735254251145392007460687059899,22123733193708652133495511416896708004127644605,11630822729522762501715916026240299945767961561563695276642995785588675838543069800581488714223081861906354009561901492277395583649553343,189803758521889072799274851256423980781438468461891883712800974160234671959650708695548124334993967002007634179700587672048965051800761768899,173312599025509986990868314138433879635830491015412373983212001657186971411093305895693268867548823257528117146123178494117649360,175756991248212582394792564435435653304616612404177,319700104560735303974796433854143339476,329669314667782341738987463671104936917,266530984729338669059166678954089651160,2765985240045132896560959587817046922894297,5060991475183430023127602633691,11630822729522762501722072589708486583144880161579342716300039494849686064584936721425902108249878301064387488664227260346271619273038815,307070978079099702552186980240160398305,980098297628140889409675995292554067188706,4095602169809584986003048173976564131252162196185458488789618274332078119208538460849671801116178106711279250740269390819,3060294170850303987673142139876,108681347893967481034702350352175644725341723318506685111737317,22580089809651574613807918202857964250189271705820068235855325046059146972464040382698232346609467726571713295464873941723284454630333416,79734545385,101487097139745656427082918267683167319976895310284946415313006561766931648748424870129181244065762781841981222680574888148279692945934013473881231301618,1200348843955804905579951274142203587968892727079214070,6154882267793533346930356730734165264364099976067742276599,13630809339458529109255876914551802,751327671079381300143742187551607743700505094623697915,2941425327463852643915156003837,1393946130502622188600899099581479517953023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18924131006286150189583803182750673957158168071497869941513466169748462643851125188865771787956782927410086877466883915902503745592561161021636402343411620368433973650339717647333933977277489952745970821480222236600118343881236394777627016437347556315699042642927894195822253881455333643589104561178598074456022859774898662838517217379482931231183748434583675333763360228926770530883816303677123695353334220999020558300638894786760391335336317924786082400486416788610358769480216730737273049937724604604730262809561489882768237358918163451796157159414561985597479902128441893010105477139000090442020286944475314861382370439308063254383935429740131255963690213781104521086173140377894290974424125238787610834131300121687777334942422431753574931666367825053302866322879390343556356681851524047570803677052322476582613447974852743568115917441292871147394292033550515223226959362283819659340796352387514563257569624083926637854015437131964684228917702331899649077720620261516123697822429339275768804506230469012952235885408927131577303925443033246297724955344473033715714211608962862017998161096807364010872069026025489046753761968386430488009239009376076993559059296993209500002105197681652426366427702505839016280715142034809443201159593513892406415305811717080033813099654377672902090123172774167870160274350803605843948269119211750451206284939922693158807412581363983208615406077471679617057789585333232757178601955251628889381092291579383825841009085587944160008469857216840554622622552693113454365588192822185016060378099608028292921830260962737394818266361404848330813839007882980720377198998744776000555176649323650025760895546851458491162439317269361592371283411952554390658570627861653892564929736017038960165983349227686386778459874654680055810047695476667560834903882279919520151234732222635727420931652253186086488277138582206733833301387251312979718883080217550351760952432131309236513946330947049304302239864271748554442270152898987363417864062194418064584148224425753205258119897375684164979190938502288358451847204801885550859003401374867326692560922653248452324619646939928082301749230411236136626223082503843777338376215136568174125873477800473952465666172304976151569724983609481614063023167486268064928971426057328095084787322416488458435239727477151422148202478077854486659291824775891253814590173943178962145122895507120093975871392465023305275187577603089276817888298022751824921618683564954707448418783878032863530621134317520213463268875402208441821520756927938998948879114175584018928207589987069530523200201850121760225454920519490145248474374922884226346175520894909717856565500008584798733265247438878188846192755392069776918054092625637676171299153401774401959063321505045505718429897104226972196320235925020399526535260245396537046858394717966046803702482251562941757136174238301097586171797455956270091990326626600133400284501379961450166623347443176268567553440348565558241569104480558992303379479849397802450536921850625034440233252251232698152633623379667978587135766687908052455335949497363164745534112584130552013646403381547372338805471441707583238992587942167239203574217562508351689969120647248921353133960004364850580578333289815176157844592601250646509045901125193699931350778)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393946129934684954734866499840595028876288,51428001000310061160661385376418729400843339432468774318775298,4763885865754938757151812819972,581529036347038422503889925,72302232515519246263486229533285176667655649364330572159181773948861161317081137171392696764145909168603203214342,65237816426535555914002828496968166632869375256727469105296287748514545366418122452368578174176121309601487494153,11419293824661850693476891519778989483796208650,592299888767133665390479192336672167357785859076601403098515312387016550895788630934848985366999176655633772806511633,44706492448415565312650539823597361570551757237893196643422084694493321365663042468897981946439302297248089114907601916763154,173312599025509986990905048193864682894398489010206022958154195236077737716317627181989938374887580978856850011003238388018027540,46773137541680851404235218095199780574912060595221,2750661649166873850688777775718132898491791079943650338693566239408799498051241493121394478087104409537248380716374518271339235744792,33103121026386701940972257842306076,8337757574734810307769760559126353882592430039262159969313,41944884751249412695007446593412132,40891873370475058327414981573385255,319035490404367178197224513405765819435,3061371239492239841495955434782221503691226651527854269457401021462438239429684167741742544085166577458824804016151933727068951518252,19808762087662383660277174067794647405317446906553956386870355709968042355638845022037319210512128065676053264917187551188641912425913389,30830530399281401352353120112778287,6590634854936677908764906952667952545709667421346608539404880055804365641674270022981412876106170544114783058727991319628303425239973332207478447880190822554675,33103021952496161563105488755924020,2613538739664532636123204107728277113674806,372869223916712185822030108047088557111,319035490642062548138483509866661944381,319035490642062547105465872527131679806,96426091393336063948764553787911009268131137057544934099786818,760353543875358717051277545123761632764386178832276549,24989166674506431271601809581186121,25151445760793682172514463474555981,24989077542823602724222016844242014,45617703880302948673297447006524314103192772615892233003144221002052016458230747646321836565613577891756771584276660410752098,25078936341750862588886075945826813334666995787839083790675371371325305744577503846027415964613131597052153281816436648366334313653967973,101248867491562818833801255341549728594685756393905909332319338,829430722539922469194208327230760610751239308658583664681648331934,751328401830199965595201289394024101842014922589969568,40891873363220617479585527731231906,3515197122908859898427342549634412738244341983117680495347039081105708182413729481362580312770232781622183194213742263591593917898841948116413852522138411572389,329669314529125799799556395602015689894,43833805914762177354920,487103097461595606283941905473415670572349140380135404555961736361,209003788051641425025703764106371691581550237823576638971256609965,196739374185507006538154966090040581302,5350289552529530039,766336201720004092378735696252804650225911020802546909,1393964077839141371465976512114345084984543,12162650953263963387602618883727490015255544065202708028641,21454710843069239734609550603848666586326768872,90987086018816226460527980110587824128218633346281,3114405128404546532645866776604649949871473470510310890731,55790046249458544006749103349199241718088816512035390344468676687642635397315947906170402109085029258954304718448587838589037598335119044266596453323487541855362284,8825956117617095491148221378515542500670908504838867843272559369305666220250656744630628128540715847111515374,44706492448415565312650539823363733901992509816120444116103177046074897832956157550824611826250230792731690828732339832593647,74707140120279651488845057663911605281528781401722125120756520199264517910897785059192879066295597511620339801328,6394115464810636978961464856173879708070764042624562466938179403944177653965666898195360649268188916536375600908228439725343657825979718728752930068,319700104560735303975318961365303434519,40891873363221060687834255539739929,2756206988885663648482085730461572498341084301993636922258715723195252192730134695733341074007024252713807195708427825277862288661788,7063966806840012286771105485233333423582390656615651495130644424695076,24988770509514605687869306175790373,334986226591498465050957731244659186992,38782482925964454494566916328758580,136925088138803773603784224473705389388,31166649991452251625192587423069413164977670118247595683993704374791988526957750586547775149440692159561121503881036053074054136943426333085277832422025479220909391586577718654,5013511306160790773732300758899110599530428523527767640214132640438594254481026161525744646330368580029937470838149324195,1419778842146258635661256743464278684573591555049513688455039334845404166824900043891629733293355111036639328819171017765378827853238,101481502951098344022734957592533963134906326295965711001282272488481270227308978553701252620083331974699389380737137655516200859549348856836986385833423,184593778540592823219525216676016913478244446420696549194868875692421180055897655922986463705328150525722882783133856701586667476317372521941,95991095520702838247734414007788178035690008370802707883708504275249673407689618704571863,276444759448492911043394041437214496981022879295681531106891824261306214806391111780720786179346152585817551426862783735191771116728764229649031080323031875309499686373,70000501414317121797631895673194814163965631565040969649012371755484368993346721266283063005157629439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 139019403733084563614434096024302909065971960541155904305854442982105024985499667473125112530497111883322765218341735949904961056677796835864736589573544609643517977360222202225384116245658878006262054898583033330079938529359825344411649940559652322587066208119483380573679482872589716249935659350305664070386097793500764726483702950755068792212637873845717244818410729636687796151026918396899237755253340266160318385798325999345404568218825857586894985824705943034588753141212997653223221663149378761311431892422605196389571023285517843409911968574943516104153578607003917941198858164273783948410741432291116896777328163166232241023964591977122395770117466931077705463349617252199954574497210943251065562193674269274399878359202065832856565724706352500427091207513547539650540216620372859805286938959384643119401109121753440357996187829130958914389938436494789689069277574081682323445031591821677241385129573519030009952212741114423365472608356773242682577818770057340980678593200385084280787242412961572271141758271568467875229297939175677026792894558126374413715097685669508556906764690195505170591199430007114510968466401238726036998660995049467855637179915999403742730395176199088832284088027861623768910756858761685196680862050803783543274663302163256058134580230305930013202105594923429883803224257981227000808152894834285781426917065246293278706188505328129961972606634487064441231711644550742175185759410625984437228579736527252967348284411171554991561081621425637474363473512762193710837743213416655063286085727845491256121598505409108408292424471206815669644066013672849332024909545109849989909073346060878314854262711228068894719874200741324494269963604960580479802734760889678772885959253019652366688498350403009805958855681332229600817385424492288163650031922614734815899130980560132759763136963605105331657413266520606349995931485324171426448718487890130418938842625361671359593752214241418777146335275565784879960296873708012728774279797077614552676201641522881312053103339640425476751585423437732912732677018443542347247691563975895678415818753129856886847815851708365169737434306775478089414965774717005212881203046371340847425930700326655780941111836847914683807947074212519637797380948242151748787934557097027604994447091785511879813314396539286346966502838570553894033554258692714059022123869354034907827860188844533774197873561722396426359143201066601679728793851655466258159247456842154335980267787845034574411703778373929418507447473055076256537586179567018952839513292727135880787502348263120075253088969776854967452145214930020731505024444986332518242581853070235393921572904102320123814423788795170034693303315008254082124307204264314126330030774266519272681156551928826049459509857075160971389015430887726296946931059062659664456211095428109606690817730907928668605143886874993665614303184226469113987396651713982156302190545379117345146249771555138418928802053510300522881208674306095101751353054549735769829602718461071373507270504112713277577045638561120426293895097995757930534762044300008220105816561416361539132987321013881101617677)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5013511306461440938227539992494994664012408884753010740329545829188328532724315946620687305668271167835258024363930263072,11717663027429545576691523246344172404578352690573989133623421364328195525405432880673,359576863383890665794647245082156146342,3061372611844461315718357188017477081571742952406588070289653281042431456826173921221867118848804565863895754843053702908335605522090,184965919972977513335728097721886326044191449431342805170812891035521242648697917994773796303036338739297349286884622212704664669089863671493,3683346386138834665891101627946900935686213390561791074543855497724023071458991877,612000891865330904996618712388733267168911407276681140578843482922380430781850910275028986231147815768469779635085100,21156323123231199492106286207349467160454474454563895450347580009711305827979045320927978905768480279482108539183742251540271,98211908843680794575157699659616359696426224673637156820174376251725270469538504665726349291552188042638007124589415293765100030566197990079160620523322,9990375893056221645953444792331867203123054576307038938080918224825697835186379441201380573773718387559922989360553239187795747870744504995567214399,8386797456888047005090453806831823407162593517194652655429,184593778540592823219525216676016986879159957691284761660740822744552762045909906719961201504367587557872945222980590900014561968830420197329,22942267012391309460767841638691999913116684900496843432652727714289923019517182195442777924651766138761847532225736114072617589196038100,24097285393923027820078828769550295,8029183033558495874372823995046253239363444696,17886177774103585943090060705886444733916782553,21454297005868485645735775629510182574873649114,329669314608361218967845494937888497629,184593778540592823219525231452070089118545136928490386685244021923380450345401468740131253446036356039174117449734304253653966768230545596403,71296769871212578982668964586767326334565525239736310575204885606721614468790389619244145952257822368369596446597191915042037886987177369369581854358296733849305959845834076644712342886653951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22319198123177118972411131519979137895828788856828388118335110231894251597264926046789395412899127099533881218307414646645801863145901287051567473630089648717281575998061789075246783895285543007950769685865919418723171884046742212977563554618239365137783727541337045723778955733257070530303265735817326342105196666491087579592764581660364921973529187820669255511312206492046101705573856480548128412480471708435117513306371021298007477550991160869846360108966941442894331116160731335875139873296869079502049257916969701929748887204525500173770972501229026511444586651392077769581907373244317851381249794611984470931179982047698776791798819982003052404482158351908906700805641892070443192378466277520132710240392124216580921408618207224604753911830891363158092065685376982392944199010737822323956289710447710496067313285820525784422257897768820906388776113876992805222540069707035397149792562085654260162849501402802441533179689804491991020232762916951434394717623859107720038832843710133195676441045855979492970035432140698659036571756114415929504770887262012215069435783546198984661947808972693001999361161924980104912691064113501110743154188210317308008748746832066639389600254838195598777254094374077219865744880981264193840872819626368669410961115857594547987643219961837307028434803496634145978928681794554414353080658335289463085328278073789617057721882637744586106059449176060639790931786940491682026761095873138977494333750946962677035898508277442800809422814446089394940226452926679125843003850044545859594177196444682464793217725692382702778922621901188650994034214926073061306518401661385365114583777516582232008203481293756036533196942293094372351715757242917706724258352318518148372848204574498345452342556795424342096688473728371241438948743712063812458652379627139888075056810609121798064750559174925698718875408378598383097536317146621867468869356125951360152738670395604952321641522850574290764836705875509236361501012461794170035522863614869664434563864245459396568862095072976923886984291431770698669880927613541146341245898880136323152892722692823835507181551159631841859415246869124073450049480241317938999213845032496637460270637922362880041553033421071506052366726810390589272610047412034599453802431418729589908041721734052042876585109522166186715405106960690616299909830579548025584222938788545119693321758760233030385109015664921335572620918404105553957863015808011361317032010361756883616715559428847796755528610497714308900388463491252751990683000961762951359238328675284677462603531664834580539456033546916449424790976052217251895283184922030823330976408306202575311968470840599843421206251542632708629917400527416419524956685403687056749456191732288710519927366805973672779694687971849314229919797408241886180344585369850060725209341246110727799446258918437047496232350314957062559749523377652)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [325620307414947437572841327502373270202568368475314338790041985206217673884221649968880180242963207068843960466641855447224655902,15822062327619760435636608608510160,174606785586916585773587567123673919633760621910367857842813793939639813382431,2750661649414790022664147863924755356881684756587394314927889044469910562067622831867033357322729015038944476345153558141370642833807,484801835092601605047034306,4852120688780358986878805810648922357384821911475941170662216430654803778104973586861391811750359965565193522589852606916,13630809339457348391521168549585349,1355813235325259106672733675777774441472458,2750661649414790022664148084105105535828844669971518050284527190614026981434080668476920877831077877819812001644455653881575918117344,81841159306770820017646736248158966820617713395890466651922806196203150229866199827204676417392102216859473405931067004144531093488509287494079576383998,59181695168873563529727]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37664062843895594975436214474515825594449881737912578622989827152130596533632556668188311162547376684589616707463467728967782940891433422925118106537792317143045412689890310725688818646688161151238651288224814918092045764241858829963611723271141172268796442790308794921539761293826903956133591748479152280201238253308742901816679432013092539232609878066212811374706297717441943610890211668841321800736324320172114323801622646708299072327556306975827313859865324868962374031723998073371188532598423247864554798355884351294960930550363371815144457408331218619945539631561308251359951554216421975710016416851017666458684531088863670418261142778582658010899155489262936244296521550007565400551340975535051439641699440934039184982696371994745999277162178294421759852653229897408428014500443125705059092572876045111820344739601503541407944497387941716054770969694804273616995198703105194977260634843799422084658815999192146910437599285051491646139962622255065814687425823073092149533221147216420038475371065661843978904835248924202954107010196486749303504344826764790301326475580707917012242015515742314474214105973339689588983442913093291768493231261637380440181908289846185933835240469594160845097853131613421358659549403459720808662277066280742460244886169146149906619270840399058730556182616600099377876725358969253418340304076032256384949860410150609227603582760848529486391217771024056481911013700239699476672776931542765848024069058572951254253753125119477194237777895596489801172043661764025657506591403088764235115359594915761057765093739984130871119262904532840685254130233127132449271378730511347079608155818512021867731955332344722426884350684762012119157660885520927189277804641971582180523070741960783457910950857693872259385630668647618373271851969007502936933669526915537711891486670339331682292251203480963379168730442827717953471861767653317923927821585622160359284084351786599540809751960302329842351319402904599697733015424076201690401171558686562632352161232832695867577822663055961729999294879808194056653402271038321950448995454578572330138797005508419573339482693665747780476834061606509024862136302114934242013591303063876189681926354828821303294040810200466356099847239571681980971199160685224698615869848698248073835910851174950304841405890084350459795904102190526512073555589764601787961616046816996435003314407933525449563180364815113740286003288013908964325191099962157621267847943206900132586903944864247073588602477366088499489022572812422345851576511423811150949936079366226644127135733068910431816150645254227380288826324088547987474316792539083107602989441865726540493499198359450797160845509172268435991741580398002693505329010285266875045963644461469450613478081403318580780123935848435261685728740786482401033412946412048603068243839513552093831481732490610889882022919528453770380)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [335774127125828860188494612295502362900596283763109657583970830623768379158645365218143720376309694218621151897601752700387697204,59179893337573386658421,70985809544747499692663,203531944803308278289485906805230477522285860758151,335774127095565655601785879247462838840079890694480208933146753411480876755734106694101932426383385532885598908383374026247086791,421300393930591134354571550366647948031908779363336044134479700810,335774127095565655601565698897283891680166506570744852295000609295061510297897496806581424077520604665360299606287633820971803544,2750661649166873850688026205391187926533415549277084148218236953955411564497199243606454874566690891355538730009300851525724823200740,335774127095565655601767526775491017973188259355936704659121761156235414503063321222034833890104386528782193365054044061799916532,2613538739339776394350456912827707745641461,2782318793332561872228290718096259436782584,13598195021276221988317359987876803255173440456015041862118354673865259854565705322950104068986780931699810143310806291382060990978992837388864187925255845935005827114795152538691178701823]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1730966292583359213799508635563617507878342420160690618424868993009489374766504415418890175188070755772437542173035608490928541171320801981143189468931116842970198007605226028977725144772513597067926632597654220152293796012938470613570779920698359556588950978449953007438767446446254798648824105867910254268149004197180417033007294188136334714560976121724178067612696069342627021868853949017295298753294353002761836224138742064959093158780654348423218307830113378810490092637928034881349772825476783541886942763971090551961460096035949027152936990786209467387261997805169649727227678503494251621835847797811368547154395027210178306760669032553864610981181303272624839602125679797976450577924833597788311682779838318917735039068174451728926165505526071014269253365549710250942845098750473732931174644918910029205590143391821511656873542330225913955378701031898987989372921087620905033812892392092769971078878612106271105619447537234619647506027366261851291861219133629177992997659634375482652574562564031587970454863029362783207414730066188430401202933798471858863111736256185181966565115127217882586255838543478381271665890691322645442426993619178252741045559507791232221226387680517450933280859203516710309583110942327480453065604974450597432662223111427772474863437264712953713394144697890466545856730538394528077217614424021479467646349497730375143209800735188623065865275097154640334070968870853555669844101669189794110031795000785261531605030066165712548703654805906258443998288436781603698569752925522506213818484869824137861195089818282081982719441750466147008128776006280717473882051793138351752193655705758449622334499305768556149773040347074360447640446258098093530946694812157901973249412258828244809372478692002121633011433885388994983695978038716248600922342828239785000899398957804282146818719910384747980762159064552204291479723256227765968266024826565947658573898253829173909946025995546395489902773470094657562925510635200161321155812159316411324942806554823796578582004500135401015810207004456300129271134847921545121601620393086757186338217993011809430878622199843035130174711294333488795893404810840274584257384564571014490863363265834106470133877395933288715507396254817226726890346227905773825587242880238891242222195291060540288543775745633656635670421998028072205717700295837862750430644037689403359274808121074964442807440827431450945270748333722929864260183108045074809307703550813036334816426673400204558577386607004540344286227820526322026490163018025558869041516474012436368599813336880632048715566461045748550791754244003924261552513754358939648779575115607037822726781007914104794804231866107248605763308831394248238059652106100231786420145845620986585371447605524409618271252310566435397516667323125197961206219483847637384190725780267121582171859560809024624494815551420321035315342531022883413852063503143814193073559279975041017)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [40891873363220027454017541120992289,2582558975003808531751255640545589252985165338691881768841257325404212135012086985415446575616776138834552481707794211948,1536637459941614518969620345876934291691676269374901338510542378502575963760879030818395866072915162324994128470947528663850783440718987889058931,346273872738874069443287505492959896695,95279608934316547084166654238885352010756528673853541728741715014091601152139167766399141984785488912666960976706528061542314971833301050489,26449302112491126859308347410195578,11419364617354390717682455436376082970275751037,167500090439659413074824845244649186434,1393965402523510928969375968092593095386243,25152099430611567965185486810195077,22717170368645815765566354157216902,2874790516643926247928673863425539957597319,3050387025087106032244505224330,5062059176377820302,5602491131662279823,8018644604788590319061212423369207897510409770763409818346821097154246554906246762175620536715534448646530192,2674044785055262421133115368593,35369076891716229999999738633816041942092538372583554842863178048586267835992973351486211791775187016036055183927402240779410,2613538739826554217584542337604206791238803,2990996126346934166977589486740,2373578570766443029786714673575863616130775350693439025286499848918842032903328419429435958943804062101401113292672276939306327712917,2373578570766443029786714673575863616130775350693439040111506768070263076927126289431399679455452879404597206297171053160757228315798,1663775129071514425733287845182460828496257559554426939074170291574229476082731594484786514697632452794257757442668428338467547751575,2373578570766443029786714673575863616130775344725195937951767818853457656033948928428966698093309176655598675747932268235429844722840,2373578570766443029786714673575863616130775350693439040111505774083981178227401093823009661282776786324194577969476079452434206925977,27586176747521873191834133874255002,1419776811216977808504243380254829580702673916759454611180182125444968178122789180174998520791620760675152000515837886132495767938204,1419776811216977810966868767533964021021227274455979136577992220505854026958005539207376172517971602437145747292750939204495530370205,26612502206824350103314315780203678,11419293824661850683573370172135979187784000671,173312599025509985938647845099771538323835855439903125374311098043478344874316238740462915522000187208691228698136709760364422304,11106822023781277644107419447075219253373183137,13827986616372867904340295091695102551642645667,265863855385808962584601658695120069796,559537440815239318031749195891072576089515930827468934598721971367,539064432335400270943280313782949294220457,30830530399282434370021247847933098,40080557159942745637151869047776427,2765985240045113087101298664775282918335660,329669314529093158359488726065778828461,20428718652313273902855974498364496562000045230,1393956765705792323400541550573524201448625,196739374175572055333279691436420506803,329669314529125799799592387015102440628,6394106317946052287253521464034725330626447983589659827125647837680607435119160756248355956179124586476719138389383529093921184983503529684240540853,329669314647975301553143210652663817399,5497683158302086134292785670399264230373995673478398947623857133518122443490796680016807647259054111308260057330510570681,203097549935487600797520488913874612853547065375296257211202428170682309092130321592381166344925430854737428994439018760833705146,9119523940463824644634406453114209629092868823452407827110970740747192348389982800063590503338811934990509243,6794696479047044867638954616674390923274152415321896413552255355004092,329669314529125799799340183236946437309,460610477334201814514508992,25151445760794124894372230087288002,41944884751251921740431847244145859,1611688949432945665660492614297829444265156,1619481206735886925697465799583976506983322694540403909,329669314529125803341727607507075474631,24016680694080694137132836102350025,24016680694064608432169979329389770,329669314608361220000863154269530367179,307095643360067401062950092,42918252224787425285959805000918221,4852120688780358986878805810677442353023250999511629650961537996897060733042783076639762303130772219146318445819006657744,12163321420428646051051865346023776811673007541577323652305,160190229720891220118923749035916928210,319035490404372013900430986895120409812,334986226631124635566177902761342575829,1524593279581448045925630017668025147466969,40988052623970416943561699624629808939871787686077061577700641973028796630240093597914960679274194560999180640049156354843866,38483127579149730976689690955662530159487187695917553722794632131662434050010512050603044892725989408825143305458,4697647409564176144615440790486142365968521881229953625524396430240097533693794710591474905051797552218875137,265865153628384650559599684782303749379,9119523940463824644634406453173517795860394078907799256069652345293777486073175080130319686956526145059792133,33103031866897103244466148121748750,1559476325536706956880085434000691600414732142048814352,2814859607020515796908202152946818590287121,33103021963376936535383138090886418,2582558975003808531751255640545589252985165335071943282128678427167348626767540931878266953943644016032632451450512975123,285803329829581245550592357409063281947,1287202962679106736687343027381430348498241142351471900,43242790587904332164017820275025388,612000891865330904996685531246311164388406714675667504341672227808207921878966712433599616114240625071033944096482813,5013688615940244889276571227893554460646249894276139670523652965760513452401767632324094323371591246554751454346513327615]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 192419123801257524828521685339145924578948946244954117683332026304402929092283727973583631031613368302957557501940161591107176167323608532585897794628579123316818268821880895964159210675879790603264534959867878805159527586037238105584792360292637920187999380326504031549502093371307991555469327848219091118581400890561115619210893082206253358368385512954646654874751051822221826065167133933818852088620464353576046636453174618926573349680777591579030187809111413707373386512408793465869821473030751253164473667622909745483729021951416838750739007441087426058110184475609772433157070163724474394464724210337990610521708946227502414628610676447448179021822008006445251217549179623122558487782044148924555339192855909706211885392553241005831173179943262508110945495883356576475608494768434522932288604888151979771956223961163980997596685905312805097617736706846892818266570503201022986265457357737249537310216777484634903387749708404031308128527789371526136143432787997021703167453020732434370355325334345412842533764343546403141494761117728207504836854589501860934534728576166553626348191950737690689416480402587864319086961604403448146451277823740324347562975310502967136638288999561215009251236431608596059666688502366136038617412515631964291041414311908219641343816210614598131754757632054072903781949394506672117283900200715194215250478728839357035659935714793412873154676042431039684031480462376747849379392863002259606953881794815913269772830825910134404335162343550551811004373465224615129861636194762367412199296508637569230259219454963561370505922959226998503600963774798420314486770753702250903756934177959627176253157998159564192507040859620888582491192524843762740644817091470310390313343587396096140816629306699702403675119048987207898337092925228977384209538235568396261005956630688402704248320941562638167712362122217337618073931222485505035165718331839865676798918360373224707288451632366644602273358199216833921373174914791139678013313883128959126227782291078008548977935554929011405645461932774506280055844787113615592277328036716833130320173252945444440573466134923422871519486079367876851937195302156178990643489240403811793085041620614971696247444819903776484608757603232615297995398630501151231201501474885624473826736627470184947642753190423032679310697608135334072868019063593864015878706764596439145979146013176557307114133971907675621771584436050027981371334823334376027161229928098264175654209802150959162210529691605558504528630768999560823827388714336348876436355646199147517858662353660279096627326057487317677000194336814039734030070317505121897775297259206152199660263189178963813874801877571484968164192363755375653593328630575579778315398323585600291611666679982979173331644189480245492754658000659408785771703701943784828128305546216909620006343995625362870675510705819659006159007678088088096368336257726613558114321816195299980826815413028805572869167215997608745911515976918832982624456659371363910695762374258721774044407640270671500437525726254854348891208786089124912332436618585926634903914741474631242874164866150767273686299059796675505481901080506861550957168301116172534203409786575164012322479046322183529978450306585)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [74707140120279651488853214263465718309131679037557068401083035621119131088741053763867130966062840127317874943506,2700651024622331155700554531017721464235539,329669314529129426577015239489002939925,319035490404372014933574755810274190870,3793307012929331458127099536922,24130680472876952036074773383703947690463307294,35375028233205486083292492053751327,2177945402286018432688543975636191039464992,11182440457154461119139640309676874308204973321517552379425,21410109336720225435848343029376591992621901366,60277694491717220136692090867441675558574671330943721855480324122301852754277180901913305640478016032814051468926,329669314608361220296425406007764067967,218009618266481635195353274313408161409,108681347893967481346918234960391339816123707463633064039032450,25150831705056463090072495699207811,289743477876763065159511068551741164078469756108913053690928729344953013400895139346005532480598327281439966243546517638551283332,196739374185465904093413836410226583176,2183421827876387198605465076899330626430602,2880416480058935785818559019464121643017873,1611688953327247552232713607352874627606162,493794873276147467359781653200874535541122563437776173896578454516155818576873704144771425087929630729035963187701410,32535451272198538085834324414047908,60277694491717220136700245476792031612935485457077517964253779350092808220110909707244180085947689675569628292848,366887698549701950804544375904558163698,484816298871379403258832637,33138537520249866112920776540218337917113088649898412881029747804743963770984027395595626458123526600039204183943398694168322,2183421827876387198605464860620986536830725,3971619957828740174686186481424,13012670534606700407138882308063976332638805907675624410799326375641408377916151850479612544215244562343105048482131297696467650586440816506211247898,319035490404367178197224513405765822235,352709141586467374750073621002786264026567894353372172413263939786185276721828861493648051743315732432373220934146586272858220321,266530984570870255953087558777226405667,493794873349543904748899966058231330168613180098746209684536967626543489594002735536144470087828159802528281489680167,7358117004477141868304208321436898800782264360439817514840930818867757540585462009172996118449962720631564076,38483127579149730976689690955662478265634069737764815651313733511491855902880274984403881047232638041216625256237,186107578301714797240720796375417268014,7358117003383449723717296005581515025328632167226559353039184116644620717237218747532545438167949617785841458,329669314529118546244638725419421935412,651424692628637951698124581900975907746837375300338979580635682778826920887581337924829832169503760393084016892421946,2223854407283919027368879080730948088597790736406806379401344239925781967339140010150505872976089597119479225566333747053553493583743,7358117003383449723717296005522206858560999048944623083174912715735283434848199650344948170720330930867775442,4045167601878200052611878182468651605796188134312109378255483037744542624998386916263455029056829245492773745886910064610,2223854407283919031064169922170607148929292381854841537170212430306227233601314324559866356187923439981850366177843224574863947704313,6969806117034863875383041759116401934224685280629959679235881865160703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4538567468679781360428695151307048148352240549932508445020221240988479164174063095171537148793448926267526449819079228189746534978612962947736503777841360874187115829458949932926965813296060144483404385635078754229731218548164006165306484584559733811827892350450575277144539204755275377122027771411761290916300902171648570002725246971609272743828514086741198731036790564486165699073790679540818166326519167263339064469012711165556404431222101490815857974457598046851873010833040150547992878413061389309131067881276626228004924728612485555467789297800271348898544377510962041902189611608700813958469864298033761546638050390859535638409470886981959536312688495222330168442756155025852573155433568174513793486963026807449684728909687545477703496920957342603370927811489194564598485872797442512648599358172044835715197182432191939918068257928607381143914292462196034788248287049395419992613339420804172401079490207949080363989380547999030224505152081738322278269609243059852808563753639213391357857849362928491827154918393686412338464214761532751321650500917817250349660352251734595713669389946480561168711832249558198399310404480632949655218951527960685621973351270049258953128959785588616582065777843357039037717326640193334325852822128834589870769908265383609837476779995422692793526184191306986481683586986862996462854745752782072864177683262994909754842942811254477802026810769648652322596473839466253528124894788800723949393108682946716338438416399861075527360605883492720244379261439529812508106826857463029358789817777896796345680280633322733830039629706372632125254136239443599676715727047994157771425520553421712807254103370220985206196315891101748526801721433355523474891241452702551589549847892800657740318841102699639877222243446315413447685342687643000754925686489478058715496371308562746654366340884438014300012929831640381493247089605071879730284791312432028983521735052076910635662060489672776874328607546987435395139011407108302020474627854041810521144668470606005163691163284609691138470690940605850855071437834879508831246778551385433670600538444482608037141654389460051119723394190101136511351130332428233194683180832380384297366913615411524009036410940518050585945636532194939503607066871380695322685593666845228532659308550888696706996347340902056670451134684479438970312545762149398283900349918799226878752580367570620779375934211124352043414317974889061344826493519367329175131588061267692767323280205995751974858158868100087513714038352495253674456549760425481612670196384221592581367755333907041386068799796694992953703371458558040398701238799714333188634918854979652408482810042512906183348965101737436804869082712389626508497523273623999688106186225936847635895986975122366267838883325130368272358053105104233822896395841138856742531845847314786215110411485227228186187476527187787390327787350490645439636905917204094588693543769505169917993177814046045480104521335247463350270226126941514661010190029905853034345267332)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22717170368645815495356973584656562,1617154738846232077641467146105391782406366,40891873363221060705883847011903722,334986226631124637632213239016812357868,329669314608361220000863154269530368237,60277694491717220136700245476792031612935485457064351115457460846670339479590214962108374597873686287736484505855,319035490404372015081148708399950604551,59181677013737565694217,60277694491717220136700245476792031612935485457064351115457439889832852518075004887743143437498706017041992755475,636648940304990021993519941863422052569932473073914437080155072752234775223269883945549482323921917027781531396057374,25151356602514485575567637347543327,1484770216318142044903510951230084994109347639131121970,60277694491717220136700245476792031612935485457064351115604592391214877824749322201300953891291582264865502374260,7358117004477141868304208442979699930126862606346103027818603820664298974125995401917660893524400381152569729,2613538739339776385887976427814843585669506,8043512440189110993437408296696898775426165542776882702723,493794873276147467359848410945880323025064971246026600806432483682096668804019346475847682329868284626641839110334970,4045167601878200052611878182468651605796277081636875758765793535653105958302514817310374847492113065706505514593370089983]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 35163100925361153888671066441124883976221241358799391679028701831106801386873298544568386136734674061966727579253255570514578763795761155512761987823954661872210360299741045483901485350308082388617617164432326432570983006251290524548915036043548802842489412668187168143121816262071159812892831019565321352776695898132110256437406179350060992864917261952351863306982121727755642798825044496241510727739468646282697034878624371198325586887405049595401733311033744988109097009864210887434850559345707505506894333430496578501533522693512192457870007566653470687126303250802358758495546418743122960345970672694189052777402674319360573143881749396060381268713422991797511526940808594169524096914327389479564217476246566202326776388834930756586783996371383451882008227942224486068300172506181029323433548796125721615014101907159772906708300634075403874406411443121479349663040649146032731944139392610786531387018106632386752040421295839732147152466655661866574272637748205040526314772774947303756690080290334589530720367282534112551154812587820675894523942994273852244638838619271364759790673673573385526960514872990123654646700488966438633646593518722190306422827118555872433308294300841471882334398850730778531374003583553278183066720074040114175314262868244635286012705887599784849118971842999383746971910608214695669556701865036811699241596386104175050448767910105557426968282358601094603045623456875077358958983047709758926278705985437575917292280320289099098331571959842619878743805552548185898479966596958748883080424946425103234265067030437819697111374647874020531937079684882973572193043154909564455491070593537351960762737778699655041503627961931020477490455387291112766720625328949866966779056496869225493700199165357672635491712175034956904789156548022483461785794833826643018824375435252252492325863628235327253115905546637571584340621082232321990878274374112029016152291957604698814198393987611700043775337014354012397402493274564542952283716192939464682023792798977801674950244863936421601333975775917450905963347027190742765223669600310209747655540423319685592424885836448324177069805567466308963062673031049562571739655035829353707141370948840661615029378362442964678326003783301331806141707247181108020946312888778341994252997598017618643544284697207208809835401543421805209480932001401389456078258892250639123045583220890461866688376865924472905335510710728054490285979085925954508207874140050132268401776769692989311445210311760923543955334292542254112367148323054203671581422267897963974956103176479600567035779424805514974652015975809218015462579073891489416087783613642856663861103899392816890858666263101478676492080484006436572449718000558351482234235221523227013756303877703230248535091985937535094374707406848174244538478350482557686009726652305707137947981667343040783672266363425111607303252400196634953741102949641817358315750634860561779327001304244)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [60277694491717220136700245476792031612936810767619046098094767900638273412990494399818241018411269167120761596464,60277694491717220136700245476792031620175251908191440749335740892900621275113978272086987711280841972653882452584,1219544683343172446881769246994610261442240842244571031048952374506770849546964726637769266131171216675645280963385036922722961084393277123308216,1419776811216977810966868767533964021021227274455979136577992220573260475644111423518212330112250908523258539292564904726707950430905,11389358239859815778859289281685505911279074436339193187639853056586033898355708376730591929120803174782751525687073078409033492357584862768336579266,271182714559489067744014808046790355652,2700651025271695108202441969826630131526342,780530928622225014280481435227164393705549400728029365837475052766063722402637858324219347644956378464056132727330517978480024920064431476550345,5003424392574513787056691755231487103576993577404193204426024941870386425606185601106956639459454905690593299199820933836,265865153628384650559599671555951930061,40891873363221060489695663143824078,265862475864992484459050771678291831503,33103358710874244679941842140310225,265862475865002155865751830288581274322,10190167798787788542190379983153425993409300407217944762558703607873070047894438865762158568125195668225404910925535293900970363604738930339123145427,780531300763651855663295484877516737917327775693758678475881085459297854070870658658795084305175356469049811712740354575086739151213452903688956,25151356602513600131871896405060349,717370104770885558888047269794362518272211445274581016999717962362592825754747607395438297920272756379229688808198553272955300008707462808001791538311047934,2582558975003808554149250308893491563484553694468203443024893501810821263290102258048591367747705175429881964066175560447,157129267905164396568279178147147259322769961659251,1419776811216977810966868767520521724445450440593994979354714079862621093450506198988022876845747535108026158690020602592724682648438,1219528307076118779221430390669672630566098395624508210595818920420048325627712071005901884878359748194289214694129023197979794742868252899257208,285803330295046700322453850898481720185,2773090872810276149267370617755,186107578291811276926689955754820250524,5497683158602736298788024837208885281873016886169631769792921458888836532480436334470898602186176967757093584285116509085,24792181391072252416769096439421913843401085804449265300859287651099531446060227081763249767379846745221158524292959733656479,202835250015330348128124853257669132436727368269086040533608389334257568411998461798548603354464528847957876103830019734090827099517208341427,38483182627598191940741679765452659165498098658155316022869392588012985215718537772897683225170379460853348019124,56226864900163552521141,24989166674505693455899647570783159,3000201921637747195440064103085298843375750787012424525602517141720194335467249532864278102747915887375768175767162543721523389246392,41649108592760665542513614932662592203905525446798414697213816575394898775514580367880535716508848701364351725876293306264505,7504900914806814300460388542821540423876393446511697874395660924151537971431168503849927657470436978387430335,5003424392574513787056965161572084980067643905273176394238850812418430023413000755574554792189717205702930408575533689792,38782482945308005550239117730098120,43242790578232925607100786877377481,38483182627598191940741679765452659165498098658155316022844872659359130993984804220463278278232479634898410384330,4125862910568415946038625656593745726869050743078140531298803213386407013476536239254318362606115214901209793783947963370,303084186705946490836440190972233788395,4125862910568415946038625656593745727597677561265793270152690915683946970914574022321584615944382581485743779780912851954,13811862605736736375125821375091388442800199494101914986155293328360964803078596405387681529237796805543943641549781761547106921585833378578868317183]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1273226828905678236876157170075596746153216665235463953977018861572316612193768785233719880546645819384364252524769441993422920226889340227911627025895572918351422036008048652911061719441705008410339859029559848119343840383481329923665919033750834799032101158771872099186973925065580597913503156553436275325250573863757957361028989347800081676000185907197982791001597501253226116004192701520485245498408691867510010680158055467616685719614860177179087862959747712583317739450492600761481792539507619128086476742359458592042530505369054001060339446463368439872908983685521747371412110942784115062631993542941660529167510827377855119109149012842580174933764147926336428165363013280028003794002741692465093289550977168248243769905940769071201694006465196595663135227593432602383090280515890906739819635424832064749422646486579722930128015280337602003429650509377568970676973936437727640387394492340236330296282114109098240383707263160564822289961573912815957414050382583583459856788974768596164309512694065451174836481435925295155505628034818667094319213128888400225229822687345065134028254944764419923065791684585070489117439219132759719278198172852491019360313163952961156196918160760214399412670538322670497695253246613931262552755374499979744420297516330112969165067571188483558451342935045443878894024309876828082607235103573506768459936799559177078974482308521582602102802472921691709958767117284397310398102159642773576156783346948460534004319302940588699412993520752475933269355492663535132248029806627526798299408367859984097022603093506126293169434666396657711429686362354216410872609078618749440864386749780943802740766644095096353824079339839848133580039492300290867667503845914851731727470589359228939075132845895822464156763672216246262220587406130376421497891804897360651037034038872587388347234503724425489561407184912811166837964210070637353211228194981790305033279512114355958232996233013163390113459917254655206558663070666264877856841718034816561564044663547334552343710223289974975714617876642614279891223796152664683990323842356657899919252886505282265146126070121846783639676309607507079935221131299099639542418177983230284719474327969800164125982683038846629853503763750024039380450329114636128610872293353978146969122597057132243322700781785865209544539697739161212994836940242115405897699260103945972918711815612491732862938229036839692230316979100838860947961001217652071676091469915483872040626952783444494774339539023535667145596083635825242576826970556741627273943440498978497546173149548894335369667990730326857694530832834816553506360738634922082610583764854816905009330878702383959640666770339060742231339681708768675171667518814276465506967650461772928951321754213322241113492640661954123795063341734392133026903963200402840715539045793591014141052250763563134313365814829770286651794938553529817204499698526491755911415252851376026893402232084603097717840698990198263272571632286274856622702621402268364557388833317586616930141318609529260160930667313272643671070)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4842033775194082000201009489466180257451943967483778239665178491211095655370635747446106101077564084972017047020071136286,25453237357399574868180490614902230616677411686784625117136510996047151133317062349028153731159091582209009987863536822496287,203951674295848400312008614626585290890342546000351916289629805520402119815292229165359867505919153023225648838474603592693174566079950859297,24989166674506431325662595952847906,315253781128394599441984838043103025374854006505761832766246615272659206857033184668645033066251223082989042777828392,60277694491717220136700245476792031612935485457077517964253779350092808220110909707244180085947689675569628294186,6863499027326020651,493794873276147467359848410945880322973167496864271164337827347577510727828070440041040967199436423539580569592638508,3070244843846939071817265163309,3070169885723486248368960384047,2945635053133446665658308770125386447170609,2613538737392605644024455936192199462497330,265863855385801709029647942122247564339,22717170354138705912183002620996660,196739374175572056661589379931584080949,329669314529125799799592424398497786934,2177945404801314540246252099025096954883127,315253781128394596161041948308787750608533451875123947719709348611854543044608040144433983983655231237552742940650552,2700651024622608455478575423719099879402553,197406584331815439165163977948061084730,265862476112614344452955567487149681724,11630811637489482197177383605322448162266012262378133093090467159700469972553701105495365973876019571720510237224779057062772872818306110,157129267905164396811806742675367267000925679004735,24760162355387005386733990876180314018155196321909917057325242838654488331541575753191067898821787211911070073209006061517697202167852096,1390302519514137668317784336143249481740073349191243023333540821592982251929789737806497439225357160351295767599559019384522283442651976228252737,32453915531416259787036344963312706,5003424392574513787055871536209693474105457654159617583556174227702983417194787870271349815690117517741318651987022163016,319035490404372015081148708402098089037,22717160465125501212314774391663802,329669314647975300668077830469458603195,499951436744334104736700253216521489530939597763716517386509878282839528377419725536164951466371998201780445024201919,4075428342637031012646361539085176403403535000315369235516819017433790413356741963882544730355248189176176261490874100929,315253781128394599441984838043103025478620001724946141455747657510210419030604957020652584149923267076830319719066818,5003424392574513787055871536209693474105353888164398399247484726660745865982614298498997808139033845697324810710080924867,40988052623970416943561699624629808939871909102882825685767574439398046692887179210983874554650448154633929750308623413783748,42144900569353352083487653755969659704608350434441760815753001087892959599283527666411565143475645471856263726364994228563141,173312599025509986239334705570679529176447690059401298399341058295652982676739057225964188950802416064179628448764780123315612870,2528848073637208661922504640986686202216908714943458490526604062704650753872510926414766220387934694788800623395428265785692384242888,21156323123231199492106287301208481659978835541806291351776555777911053939851556271733173679482917820165381010440838518516937,21156323123231199492106287301108340963920865771718074155089797081896105974384896544032032927239910818463502707074093224668362,21156323123231199492106287301108340963921837224747046753596528869781812712971394585893969690337375921629100843895125729979595,315253781128394596161041948308787507774921923659097934094983837249424098604834090497157292898452920766491854054206668,178639515694525838903598996410161316842276703038515530008047331353608945956322046658984094969577106052631098930056183858203750570539343785165,6394106317946052298348939350818780781191725612925400100894954691923435255582052779652549901462052059148127842927970010368050562217493749319803710670,315253781128394596161041948308787507774921923659097937385992951891836182914772455611858302863924652033651580751424719,21156323123231199492106287301108340963921837165449736709104188923050711418491759553238771515134868368448114598787114594315472,1536580894217586740221867638092282101028218570997018473271003730594695406710592782316571187551351519049941113984910649134148509733605078202428625,21156323123231199492106287027702000366045346618886958319401518253904532556840205000017445713890743468526124195847967466433746,2582558975003808531751255774061076777822482477666852374881624305885655705780388946501321780289022272753149110897990544595,6394106317946052298348939764019113856797294976208822091565125727210025278895167207927476562112645390012630790006558334104256162286949418302051560660,2582558975003808531751255774061076777822467656279429998408609687065063528980614842452761493006174591631647652319187807445,21156323123231199492106287301108340966906322959538918397746794138241714357255372852486477886370940531773547781748523001818326,18172387884201389241544062065967633880565479467627524148653348861575922146874737416121982530885605327580379361745098488695148605469732057,186107578291811276926690017328813583579,265862476172035466486101672482417683676,1508689882865561834958048469902894963413823627053706465,95279608934316547084166650544345989149133079595240530178813600716878536213725284653574853591898364207169662101396348982422482121839056366818,11630811637489482197177383605322450408846346896768580275508891403921631646433341407275753491548770155973480340353060395465040592233409763,103124192710437925379075225555564340606330224543645474283067534269294189969313012993866303234295595037142612869795165291591761136668848075200353330638056,670442777016086469039038447400913222084301391962618342209126862239303267756516819707425190662159321370448869204400127747960019291839539279077116999882616047,81841159303721492802628091360453997919272848446052828559173881923690237159492901434039260537455399715544800663959860252428489880793432456261025833004274,21156323123231199492106287847787461853379612201323667453096429135311661641337091982460379107637301733485708486311266824072436,11630811637489482227441820557147158020464671533647193092384346920493002382310034849282762252566276553848010064632108451420732871235710197,265862476152228425857535588083494825206,40891873368057206652150337725279479,24942071668678883808044907817035491112385873571204770772645528401825683953293270232377097791478250958440458105105036010733822377424170233,289791500624486714044874275817917558010,315253781128394596161041948308787022092883813619924092084505754112337306068360158866454971795152625531329994872171771,2582558975003808531751255740686279341558269850938349404218879623761438099983792025357815259062937582716017023229504892156,2177945404639055260999187096408658641693950,315253781128394596161041993125568705141847471546413541284899532448194544329143199810916843566903538171025511885679871,315253781128394596161041993125568705038075142953497592928120078281795825367719036603663198272349922397155313968065792,2582558975003918651045077743927005511190608926101538368752151063254021897638354292152248562121223738102017650215849405697,315253781128394599441984838048573823920149876715977447625209582731734793092839942448538840470824524283510277797948674,38483127579150278256626205425693007977604292768328270112579953906753542399687120442152568122020932196410889186563,315253781128408038457384093408473758357872451375780633977454303270969079897349764882185785340513598436096528311495940,315253781128394599442118345387457432611063483930706562766178537650456570856301330528470454574997332365258604413037829,2384669249542926289225328943763031001597690946543391796231371234716811713453475799624217370559478714043884987821997580837536670002438,269435838515526628199763274255758199451213854552968262656458731743711691335325675090802417794188885082918123072252282389194190087,366235586137420311041269956293074552750458615130501763356900134593380590740804053436474204737835627051189489719624069042231422216,4842033775194082000201009489466180257451884659317562881077413012035771548902086411364249671152415409253384815851516046601,4842033775194082000201009489470254329404657403818582260461039898791441928314583275621489987952863999283802759074219666698,373681720569873671259864330321115114139195195148128334668124143348113280296203925745325123668435870122097944862145956914583940363,60277694491717220136700245476792031612935485457064351115531032605253315159548121543997739050477882787000689470732,38782334373159740248821775026072845,303084186705935610504063659325767560462,9266307851887189221377498990413543193303848982759177819030176426467955412459645827780071690737859978930007315,35375028240459040946840306228243732,9266307851887189221377498990472851360071374238214569247988858031014540550142838107846800874355574188999290134,21156323123231199492106287301108340963921655040241090546963335493352603096450760556916202130261814473832273892901403739925784,6394106317946052364899105623800059939640346234433518629421992301448163420284454770172057094400059583524297906072290742423262377364688574149898120474,319035490404367178197224585973533256987,11630811637489812866393346944736243545971690547301919095326546181599032156028374196640429336435196788668104034943618535021256814826204445,592299888767133665390479192332692852869322202690482769811497348641916496142330950967342366964789256926881176946322718,196739373710076375202696852330472647967,1393956765705792314936437175533460905012513,33055380998487433756127516657279097578683926367909986339000885818648936097466784211862388978778058518180960746213467391896868,9266399682788716996534920652008301220130112089562360209262230349857076699548969585091507310502465998143204657,44645795060774586171867862624319259575933550088119641368571383135028137891601313570616342328576991382782242565481,341866418903936586689506550377207668457031535977544989290126356213293790378447902282086935182349336238059537561529634636834123116,1595427810290265472557614372095408727015005234716224910,2996128588905393438065801523688575088909918218975950569865392674060010674471796661585824547122382451652872376130272865707,2996128588905393438065801523688575088909918218975950569865392674060010674471796661585824547122382451652872356336647646681,5120225189804528710849088695770,16318534511373303725969069206955114609438578903407142833129434131513621257028568784924456451457150521524795222393197745115513602905498369933295634609379834672340960828057309137971154365951]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 13954208634425039392797282544268184775241148133556750902847044046824490774171644897556144112507956086750280388868709294484917860277011205834889170578859126552749155746663729763835540521065957523723439676331787133992174646614366519483841580968766663996872809936943044321091954514610078059468894074142038077537816245217185275398082284841105208283353848178115190897189785124881240102802008394010207860818396045696807200171421522112253172877670706408791531469338778155887147435461417981131309529128829548413319085106979735480404970743243031324894127231960128178102464284557717095743065752987619194943379555959979296717699659548563974043737828670887177998044103259422651324246653339526640892373668233821480090504313044061123903887160314535066297557566971339638127967025083012086210928121260011955193535272651707433083351299311772795397765469045662985144787218762317732074133948172304370241140230150531061035552595403943031894607234897900641019477179020001605140057078674585373036649162944664224247313289394381535217626969083081101025570970574197069092195883516754979270180251943063357153920693947226742949633691543281860070679787136925408834282465271875668809524595366248909632490376466819967874212555758409279455299009121409934242006915182990362449845021890697156505474984573393802014483391157881930938040333188075346660664904780945642705520694905435204376317519897244029762643389550483570144223796662600274944606122308640147433352291665496596324416865240460371069501016949739513196372518472770658681037808162679362083115833987727128380388932079492579966575582495819511354595418253693513107893704516149837806126757029155678118318484762330797246297211676192901939738723556579839242144750156046703586591521750290112590951565365682838485172248776318495843456079557670924510389830977951272369359635022245960483816128081647610223358876682181234055309129035340376128682983579361163806573689583286946768399680792030259527740336417102700872986784725365577948419984959817865017188034282112951292621330110220957739964552765303167757894266436263988867347532761295759991338719157152035024144822094753978146258423110200336497229656378698316044625980696945760347058675597290643939283223527705577500374147000238340986296780713111544184663514848692728656279515202041854938316790726393149255124253255697334610092423277672351578967602288224754108630779667211195332169131233606640311258074941782339915302937592314195509342094760687676582302448572296248363402327520532007997970181681947444660174860502442006713010761439019634716915245833010398983565769828455181174742951128014735815752248881054984026355471667894311756873943629491075971652373314271206240583634933135203903067114351194115529769334280200698652356495436210822935586260247619168531960003875433034875891232353949365174446698558363254858673640791487887772960148173725293620468958944468020849786738518004285791264002132686822312944754766312294855076272221628360260583641632686062822343849129271988825349501885897443061069792799075253776254134130878996423665320974566460451817464575581995391527708730444753938482630309748100047748575954002496367412371550966830270346244714095197081497265389045787425176522547025985006933490480064936745970370131743156229973380270799841864516725294318984021639113495965627732459581)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [44645795060774586171867862624562204358724378150026817687687638150213686574234899817867415211347131280127783186086,175391615817084502703050349654202491285213893635784,265865153460021178439473245292839055199,1508689882865561832964044197116250883390865567301709695,186107578291811276926653926958338158473,40891873363221060489695665290129290,365738353137865409919941530620413578106658344235258479123648175028158852501557829082551468667327711913446898728546196,44645795060774586171888233979761260932972604698479043036205962093821707137359649128709266015854221394460461346717,2795052118459780742412143037821315971004147768174305283396295877273314543739011820699933085339506762979032321540427442548671653195768,24544285400312983044621607066357170436913598081320266656834878486432871722855143870518599948170969693577818899885550211280892,270789681139609057330196616456430367331981673275439142629020727176525628148730539423332077554494199247695477017619327392325677055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6646336596370545031726479794858593706026168698404925510377042646301736007119874814000684595539054535630343092436803861229336940583993591979063677666477386349462906704235884645327166912169647274263375016995907738900671933440424885253473487325090291458288328304794297472335176194124502246740037562494280037086284550433802739873111003705652139089499965541214284671039396723103047483845271880311439871019686678108383172806443410695100007432158181100533473151699451514965746859640436256984634368374010793945601899162939394815363187292205517145523918996123769472154715324825239397742639987395506208000472165710292212259359787018906190838277463739382552220111171487094460422544090473254443265070150778561153019839320412934347298843097244707482251458471119153985547165912498076694386683362409722503306089658725573676323613455454127382363815007809743512304037124885556472841771247990686050864469208432660299402816869428235181855463317356995310677828998867078066138232177227390858499218761537469217943666899316173238513285984833408504558472722620574548208645351619719103820499982836375129569980995947169792614457312250049451291538653166898893932522756054840130994408112919474970792753159946262050830314659808830829723285455915393440442597565210042846498615007507568620679512388434302240713600855644453976502625195636454436015162532390367855980947594021967489232665267343699294063624414717001960894444341053692996307906726080473135378579602094611074747818705059848961472858334483170086083305338763747100562348618374325865874544536056201894960723741893005220443570619845821096876588945273850800175129682934918042935307003813742995115915322380461306777395487051278734805757764404812397076944013794846106084809975462082054186156970432828011572810051065058976724220697258574230991179682693141028989364407125754039038647292108259028950165092623738451603669788156732034726464651391504474785208883471787904988879533453216668732884785908228431376311269865178346256907434197823348241078671288404637966293252759669035195069076427292440495134208463722297064489443203094375527731104421212061500274064323189327480753637671189679342864838273045716405055180835026168844601436860762870897601005695827881941770388918662306289568019510030858902283178140509159675252869324221108198366333802903584744079991766287888443156345203323550044931385677494567710431533798202227915533474617870321993663389038436751809222359233474581139559799257440487939578484150492672088269952841671863233656101634217813991820905248523248415681521873644239620645732758445304810935653091632650430857129768192199065294019661099430753439040955502233469165876781486129703556550911419445061566024460995021639552935122810129137011907533444461910876858855945865819793783561447057068120185015141832368155002554243533537531183638800458336394278480433951627096419859067183326896)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [43242790587904332218061015803473947,315253781128394596161041948308787021981717074136630178670139555161303129949431583858582078069060283996842986613878833,5449926154879710226058088699287378461758171681095040778323939353431942046742208384771577502960166688484601914,55771502892700373840585052289926737849375002398987028349781617022897074254,8825956117617095491148221378574850667438433760294259272231240973852251357933849024697357312158430057180803156,22534518210558674332431522235512390679377231553180488987853616181076180482961858891115996653680098279100577491233908145164630987615875159,8385604383347001760918943766676849974805493282373949296473623916689962165724859941547913749961285925362315353,325620307414947437121756019711633756714961861627706288655981181297971391636266922350798842753389976912307507446828923855852122202,21156323123231199492106286207349418259156686440070430932047142341071721553005228877425774042475373398180753371439326713458783,96427464509344333717680926395394658075813018361762420617392224,265863855385792035113829421309820940394,148873880002639391540560528901268496377690145271674619819510626565773783684131161202542858869216193557692429630724562385267327513890966843526,257928176210825980588988152223344773981072273316856602447522147627111008306254286616023932716206557131679993518967441646256500882,4035080688291923065933534748203014841390773834747536862737397431156767733733584128736178545959285337521668359633615564948,203097549935487600797520488913874612853547065375296257211202428170682309092130321592381166344925430854733802216980174873309589653,591068576073496337915162291194602082208482014076783521306994429073145817043270799618490348840080465594627855042588822,265865153460006666459553308101034127575,139216639958195167828949849667300515538695058731243,315253781128394596161041948308787750608537976439307826831384332123685360351262042890410261213313240787128592753602847,57271559985766713605001710313083835082887764979099248739993813813604149761970194234957422853810702960704931082626,2482854357028740152473764021991543396217229,3843429330152660319046376595661465483683865665874847704232733818550153316664831692724085554915118837765379544245524869542,469168619403400917852174010883290564404300826587863378451090706016988313378547953372802686921509585164494058144510375,2074489588825793159613685854103701970596273,2074489588663533882784472454683326941344184,257928176210825981040165215643226499547734260415827329364813287888326596474804574642403902250670332232955899037274655720361538038,34692225567939534734872674838253785195128939241300115862089100247663387343903668215587616321085000082516519943768937667532366388584237962512417957420564811142070522758712898047]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1387800716059502252569205027373689894494877888276232235159130592309775995668715118491850678716965255329594971825257634003257209307747191922827997358262454760872660270407146499194934235803291654587852361155174216234348268973817854170208469591802631670317892762606525209760210962975525526265191859780503512939088297179731050391259834227099847091879335176797228922116785471375921693038202527706064974643685109659008092436193339110147799486355143506448078886875556945086590835933879398278222701565787459627809541589704327449886978206224095903551669663080342607025039556146605113899435267037723442532170610938480872352587370223496499762369281893126062960096102195284987547248270886982172771436061612943030247269066263198012763709880887311723541120822633030476072329536276872841850892790280399354631689942070827648737755053240931907707589346524403574229749950242663122304544591557607870969139166969743912388433400112977578529035540230437885953384658267404310624268345174324357734085308712727522283581486171604244210205321865269256384613047018438832254045245540991211118313936912372864039010749113180133445688913883217398701543955644717088520816293149948363406592709624832611819002571754632562988298475659858927604416997979790584057760316367951504740180811386364400162083330386180060633925924310483094805468172808337966348133171288773402309652520177608146718306694992242562827653994399315602921811793171440059644589645835236476309266818460048505023850995229773255918869340853354104955612336775324268586517992249740741422459073909742907543111581230245729138919689429619860420419915508503080799131987499753908947734394194956994678784613555091126340701495560581373514937392854968769663427543137089618118042618428895018052564521998680772757882957657281867031227263341713178499572158299850368327535115935025972179130595850102719852858006550729129903935766975729036452009200103197804600569058167047467992108349273697544956805086960809881379384563928291708592056598933563839964445629254160495424653052461230848532124003688588540002754048348441538972640397028542161486179705136605712038101920985271556838857891151217897347053562685092817177244037685839332726251434956625803998028790592667193898183174569219986648842148756625407243403977022723055209030531719934685690640008304439597749205161637805984752859296127210761556747255948627169035678953869268248510767216028981445609151633326361392926250638561558612455561462915552336026088150699552083840986194897058119628734906233440107074874846623659161629994222557090444036306410282337561987016223787382456484899985441712713824561304428511675625465209411944071758573597027391820991134368979551815849350741250249468890506509017227033446797484692701105945585368677604006638700879501081933987518330578288723872325836169644278682592425572056311549123188114070248862945530793585929726713267880613634718465002353050715034608131138084851240880179557201651904)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [412553494449969594825588140942959544810270103099207137313941285738668101841655,225985959678008653015776373927928541997,6590876222075890413082427800355476376521519774641751217326096477693609040877120119124323037433923232365010373382785513886285675154665749211772561855484145021768,265865153628384650559599680384257241945,2177956703320547021493204361983045155697524,57271559985766713605022081668100736792144274081410170661128358356778862856375784120770111831170737941960143778773,3843429330152660319045009497155916303964282795938542272463900829225049294678990143627671669893836557977855822823833056255]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 929908825859151298628842291574326866015574701189979952411785835721382561502713689585824158720137706289452527999231579786270327393850332751413061840828886366371949443401710782112115606238573497813607960044450077286849101900257029336138212211001416665477101580393061634010680834401051001414648204915817247093556987576877883339343689652460146159155561317811933816911947951039310836005916256643994758799898414525105502076808298588028103233717557228000042274203264723317353901514067338581941827121206455225785253583423359693455721281722084566440142688491124993651195561753346078851696475956513113167066210062590367292936527453086489259130724551327099318544023077839548721478763802239149714111937343607732794725864090783481198911678266960687899591964004075189316290920310787790881124319123540318915419405313027035844920376001353951253556173994140864063506115105170746420479019842597250952491392317033678716917773417594900913848683243012361901334486282880594659726732566862311958322182805371109141070035979337615480241985219634967840853088255342144758390567703547461950374830598818599591277239022195382432132613214776121720241263174826167162641330637892049783752131156611293110597906045177743345069262238430394762939270477489277186577236253606838086040751279692976035210974669987145124700717886152203757745657073888454946064042376647067916836981516362543791829849086200930794063537819820487560950303308973456676406870444973905975631912620304799563378849556015258840028178558191930769855186128552667981930359563180577880764399970595525245392135371170431487727390889599421601807996960811240272701253679140576643551965306550816321130874170976018847640549614233788356381680586870997986127415699165821352778836217435936234552982850165245800041442507628243103999521496329867976801870916379218843113138059515426393849393475799772622905981068991329590118560631432689048051244340670696761503632360093667758945261179315885403787056707013876570837233752518735487523279058060772179564582564440725134932347206952427237211583637453365178425603662483435598204328265424356891083073818598455465378161354106516786298298555138235591547516257382069945702381699386566016263252233731144599439774223004434571839603061510077541860047219784617541609599693848610239926657411748541820723762615160511246035174919344905568668700384638086918752873071824962173385505383516320774054778508659371393442143087908576041194673537688526211038884469749313051566539586296221554018422872250249678220678536263714689160147652797724103535772750181294058300989410062214153913464966372937663340602117058499551337488633576204475952523059649517000325625268553884316472121255486166060926330851038942749699428520587063299464350098365305754558580976718463869525663796098353857397270875581438909789388537874271343659431928842262724829445237537618845281896604033391343694517156449004)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [218009618266480426269407552288738948213,21156323123231199492106286207349418259156686440070430932047150569197379665800572116298879063452039288613199987096392132834423,21156323123231199492106286207349418259156686440070430932047150569197379665800572116298879063452039288613199824942614144201848,21156323123231199492106286207349418259156686440070430932047150569197379665800572116298879063452039288612904677037434791375993,315253781128394596161041948308787021922419763208485110581623771327694947507986010853929495784475430222600062615270522,2582558975003808531751255640545583283588462700203910025884661934716477009985421400915390429446615682426772026442230379643,315253781128394596161041948308787021922419763208485110581623771327694947507986010853929495784475430060446284626637948,2582558975003808531751255640545583283588462700203910025884661934716477009985421400915390429525848682710386187605767206013,21156323123231199492106286207349418259157293598218854890271841872625424587114777008178582279046691012597714992247227759572094,21156323123231199492106286207349418259156686440070430932047148923692822344594529961373258630674594431632878510782515821786239,148870200381597645030677122949491063354732792144206101110114521680612597205009280298476435338972814335488425382446084065337039658326153081984,2582558975003808531751255640545583283588462700203910025884661934716477009985421400915390429525848682710386187605767206017,2582558975003808531751255640545583283588462700203910025884661934716477009985421400915390429466422723055338110841153238147,24792181388609326269228575306869459576849007003820343897851858907553992809097939647507466594839530133633906792903834584855685,1419778165224946594447142391947503365203856633615947243359847854361903794070104093361796399547585052433241145550421460927599104603270,38483127579149731277071022491390814664936442568490672866812347081302861983811670286020277470936521776461697365129,265863855385792035113829421309820941451,21156323123231199657242669602534910796173543153254319229741325453795697808669618550325141252318872651031936948728231752742034,4842033775194082000201009489453956052240223700770777385284041058944232795746915141693356944206344357547490503526736573587,12457560564274896733634739539306342295819866370975441368214,2218309067895677397648669995159566734521101162726169078443161052533443235885655829708177070621016858458305728714776143461124394824857,249067204018565187792155802,173312599025509986239334696610606434379011575317056974719894562683131385068914610541552337964538452854119439908254780456777659548,21156323123231199492106286207349418259156686440070430932047150569197379665800572116298879063452088811050917438652470844830878,329669314529129430118844144829249107103,315253781128394596161041948308787750608533451875231794088798111159280817027468481204034190523013236738113725406491808,4318240752009160271842098951329,2582558975003808531751255640545589252985165335071943389975047515929896053041523792319326554150183374038133012432978818210,285803329859308731454970132010616599716,1393956765137805609408752914510699355714725,173312599025509986389678147002669283896236534865157587661845445573607200151706185134750419637333834719423498760361526646758552742,460780046544660568347487832700455047987356671159762395843256235178,2795186825800876944110643155059553340458763999674254505421141372404915162922468645634201291241071836521768798624289554515712536589495,2075168845918293138576165688019538607668912232361471710802037961673485008991532216,11630811637489482197177383605322463847315200485606017869137323824716640099532073663058539859770430209323230090150917897669346341981107394,173312599025509985938519409174541997436552675643856233824649985131258579018351308121930565050363402859903560764536240387523720387,270789681139609057330251664906257895835719696330712941080152321919086188078226778756933022040508477088791370100146285462476141764,2582558975003808531751255840794367901841671707220929987600427598544783057465028472480868206003260476035140195504013554885,614076294861550496785084036296,3070196483567347374698796463306,2417977840036426633589828608601156994621878206008197556881883873833967335697498129526261015074590295954332442271317207531130542208206,2417977840036426633589828608601156994621878206008197556881883873833967336902897837116607849414789366775281632020676892687862966891729,206035613317909352584508022475714573522,2582558975003808531751255640545588755661914103897878750256959410479427934412137213600365539245046297706412670395827205331,21156323123231199492106286207349418259156686440070430932047150569197379665800572116298879063452088813469359427735283428340948,329669314529129426577015239489002943702,12588402430473379562875393744575725171671169988237972934944767365885710839736563217881238306613838500803243392300739910004153767120946538422623909089,315253781128394596161041948308787750608537071813610660298607585475362787590661577324055657115778033157583000221889800,38483127579149730976689690955662567220195510088227178899388135914860715853444578439907562660981958121516712441233,1524593288912346854327175563295844825576850,591068576073496337915162291193109869613766269955865854080055812329088935571758921818521827743172772105009522186237415,2667481558343249404901425313477703735008967570454169916669797837314309629416470915390255343734769770832451868388083557634251514033642,61754196194555627293202841099587552602623331451782185966502559273061034027983496058762989101350962238616973153971728730944918471360116098525484541249800203831195135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2161853111468396505425777545979760089762992934088153330347529282549099352449032017010475894858170194282452970106579196450031158117989321658927075799844926094413905035930563661378829626914430601152036889296843939102142178104040101640997441174377938204009574364315050827791871930812109602194479301498286434287425549823371211786418617130376795357336106251514070748519385716399741539028125432961612554595503818104662761783292446112814725938915385284442351782855669616233033604325182741440546693546750057309425506724165874800987739273294874221762659277822307112180127564678432819282625985569051888275932743973722121386560803930494157930203957058309440502274735688452868688795716209604812159265266566170957030274946824018863917723459147289642588684526550915936945702104464925932112501195753989589885578253057294842449799954366228197080244965493736202884725338915806621417288615922071291613016878192128490612955185145055176272365046427753112416924826252108194555543393143101799120831622951527560895873147055924435793266883440510247052483189945799746275219933395814413591100187667997397340807697541150838828869683151853701934870167629338253956782660288326625449459699785804619587895763260400657183223238617276660655289150911293910322820865518166362348698819454066729825189811474608598475070659380686459815190535707966704028494049119185581855640834021952753295696985488261198201298888507404669637796821797449920238509420458853878494144091929993693675396430358965261469990837822471648905669031455959549322085656409439494862124410220932025170356995155766050631674622783151081312973308131924505548374093209984863275366066423504621649853261202226294833043032999203949475189290446679916616517443724414168562972970300670085285192652587556255710837835565385444611595517949424757867940018550071861382406346979237785369500687112432818273161080865225024205603576614667592571071137282246341881649467901906748776189836047681478254970580151109784649689765144720409027852549961385682700789616422865706660523240287013369539900163204153815791170440365076861472164416280770854025519550415763726031757864862008225542108103638623852093504018829431071410615454768210195984038307628107662072583920020263416166826728434697797864893645402562198858400194188116684271415114818500828561792825221483803362623649271055397938814084891664509742995559739442274487818821784759759433060752870336250435077845271252851092232112493773601215910085641165816597197495232641087340046679623280083064977280839743153503309796288257000578050399037514782735301616181547117005683493359458411632217155453473362723574852035775479042133499807636486163830115843466043932079216444820011481694323385067168502851501349883444165389537734643457237149085789727630586968434867260131797203444860658901017220142701177571929392527141970714192888535400677884728128332216360523981506885566959656345056327988403309580273785627326137117686994692006271743590671187059093405760328438033378691461262239044472774089821668279047499462345294869795527497149377588354142040474168911806202299785450704170128768235910364545274342706927259518)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4697647409564176144615440790486149605734973008319587503825399498008854572667179034616616734137978042303231674,52380518956614060428074508453891524679472798999439920434288779908184411789678312782979620428589773107468190411758576685494307593318547826920779669419709,289791906381628390867538528245201123006,108729382603,13712048910267386045611113059028469643612473570827654224704061764861984710607848683510387669619899268529517085719334481054265652251296668535331337932,185632118050380002463332063992572806728087566825168,559537440815239318031749244891733331555194706027305282754217948891,1311039372728770678067860958893619233188098618044129294422674597007186274667019650929071530237357085425558742388795020731927352776175151390766813,4852120688780358986879352923719592817252907315498349640244077619993609300624124009875022985441688771222807657672599516895,2582558975003808531751255640545583284924292151786056428692058633265692548918274448673983484278777669316949590395525904098,52380518956614060428074512515750076256729303062467938821892854880447299600856985949485579719136096549342678468721115115117868526426184590418620973168357,315253781128394598621765816249473553838931667329008976400046581665770671347032385793687312178494304841391060503607043,1219528307076118779221595695025533406723631150216651388394443421418819384611213546144349593907910690077394319192957395535763072259218682574649092,187581813789507442159584071406360345656740217858531965106427743606401233544482833931404807511759212954034538700952640610111644066847660291845,4697647409564176144615440790486142365968521881229953625524396430240097533693794710591474905051797552218879767,38483127579149731143571832746333934515247585932893665704143314431819677541759675197717860460682837187296663549772,38483127579149730976689690955662478262014131251035780703167380280956837943791214144523631721741132255304492365791,173312764309685863580120218188160595230612364679320865339509857755334802164872025172253428898466768883406886407447582097415452650,21156343299522200144033006082386421947497136016317443209671605125421957465482530890189624162968500384287945852978043474262015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 52852638321913107299695726394221338750970800729834067318774690099743605125802550469864925556615236571333311936246994104472510475349927723369641036441689672604718189306955478166037611690903019721117478600644400555815581383128578370107938392392594521201698801046636328455419165255703417741076761279758020890758852064638073351877699292438715136369608330229536321204181421096983820499959389904958086398566952388788903591221400409656584404545566138436680829950896261256775076496890236198743196615510290039602292262143691263344844771311812474038899215881180657727338684593875502629521603116932496863671532645492091945926196623480313637446507155964065771717991196423370360446121596524533388816983809468389574504928604427996377618048574053328789644170289948912111717067339119752251489975219876305577838793916609764588218657530512012461097330969320102717103002762292572700928909085297576266941301352642373329109469105743880550975812131201459520024377998763482533340943673554123654039080123436524118744637302054627706203675824884727394116752939088156060362375672181194556365987214587718287560816685059468891178995542055426326842332946622127784604286332211046605113569866923710093171136320729906942261842879232090551163177578008129891239976235933487074718897813251438847125946607801946994525186301882632691082130178211129693481635616704734000283453964637443616733777530999618928372985176668571119700595476424172890216271312496479409068960492074727344977453537966549968849532931110399735219578872178523476334755454832932757195322517298356365068961536351200410890699883294053895138330805878106314696719154706850136016772297720683852391374947727226156868856079760842474270169768991862089778078847878431497152690218311596700216551843506921389571086932642116818398331872230049804393802215308673493989129968567327165675246840160194110773069480246705550504122073650617029033110383924530087238007925247390543987014247107308923548015558525632516940222105883000322840860779850361296948306779584146845267496707395348303056159303257106911270828539549714596572733213216669986952142840196579873913348629815017599196570350659651636759377498295721085592633987284484943461985651936234567833920284900205530494247198220669319123941728422947155122645856354365400634603243674156121420058308964723650173585054658464297733802250107724309329193632268150287708458342075183786728207531004594071670310171539734202487226869341651330830034458249815648391956895467379543800340575987877703190057733592367132287215104711886329006669663940307675612802017054801734625343442591607856392893089266793751204641125614286268391060671489503762756691877201579494112073789094730816723205895550626100847352505277522258472559125608963513124170064179714011662681009038710707912138578760431041812727364432787334084887434433214680973956338347988250764149414671168334192165409364395758796921318370537367288172156797637075240758988318062850730036299301)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [315254081778559090853229255711829989366195196728109114294599231815933304604348208727832072227706733422648274297403567,11419293827320306675143201917691316961883404466,38483127579149730976689690955662478262014131251035780100295873517286500083691116752993438855212108906877899880630,38483127579149730976689690955662478262014131251035780100295855556526878996019566106807033462800585764347683387575,38483127579149730976689690955662478262014131251035780100295855556527057440094109567458133263161501855983060760760,38483127579149730976689690955662478262014131251035780100295873518017250902356568212095281271570250416705866152121,126542986872095648754764380965356811249973618075126191739811923489923251991375547942404675334626213654971922105736295635680328529971352025283,4697647409564176144615440790486142365968521894396802421863856690195799569598614191808991400985680958049073514,4697647409564176144615440790486142365968521881229953699117111850702739006810450945367955931178792389110249868,4697647409564176144615440790486153224237761674450694490418681019505974987354199835884242967187478289588533690,6394106317946052298348939020250443806320778150961579491592263425087906910320363769516577387937189242177208181517379406544923516699394141184751417831,4697647409564176144615440790486142366410408903535744098060758485289533191269564817432114385504369408536066555,6993497283264212497256978592956937940380561106433666430108542853511744345887236341956499527325144804341994744877139484903994945351743968748045974015]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1717374434495051434912189708441302375138653485886146041133160767728059994637659028962423547139919278291719309472886390034450643224597279928549581421169973109277311014934868701916644935369792567081247406288643839872482944683521927504043756852107586596654694775724924314507031956282894441410620199408134417830534872781473016204480804760266482572547897131816496603573882649021206299955755579645988432273045315279172510337636927573085849288275872254480993670035410205076038702126039966939185773635220758575896692358743693911088534721539817520961584538568939826064194975968803167345300481964321363322983873906928500735618751632724304651405920887240532983106428326402483660688457297318459769231552329383002068056478380177921697671967496496937775324408700058405147813200072616010964025771152279369713952075601796884420154806173281611736691045209818270017138635523672633997829785721483722100221585252566631471391315063555012318036023753489673560955771237123556397443233101573022633978204318924634480946101532850419305080960175363724070320150856712678159745107794141540646196731755191114753229809868741218816888085577360857102250295354259887450382645041752988639919272349690331496532031410016945187790479783996949258506375355828039905227468634348285986035020503091703560573513729338359953615835554767528754083028407500154495491443378617066058331909194466790378301620030692737917602592840370829614376082671788054453114090164802235689163927013420305044774888916665787118992904011507217641204184537399813468916684653071079035207530268498525081237866798147838578151845554473896662144966666674894166636016457161225806600032620171460999443259153357231549297355769385608314584193246564756276340189734374367477961225162045548512048479498720232525867263902718426806922206808917682579160078333145791486857396986103908970848010830697394121788067657209119487789053567381869808324586826289901871084202782727779681896993072825060690679788216357428169094116717273850507425469064471725904738707052760114574030636354023101541166432794021215546900734698391645116396024941345356810537801945310728006080445173757076945819618229615875699849910756574510659544849722241968023193190342838749257037983918491740332413320230835842750489042324669679864996392780461697273232429467002992767475582262387856920598196029959418396861471013852465786249705590124109523449728643625057275401449698257249602951898317201545503930610263717847542504041796631258430588822964073123483937119810859188691780075519943770524466169757218582579089826576231053289059346224546430552008378616243963910524136116463170629432399690091564884859041840519687961687885235257217762866052490914142951155420644464871798615394693556519673860418990278726397093974463905498463173025189987101863614597220158049784780234016028868188574465213858189858787896750673911664981526377324837224401828682614471999382207608607509522284335642)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [573443287300314470778252049619890425533266831204828323428271048613293155968480797213420770508057230817853]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 62 s21 14848 (Replay.Compact.unpack 62 14848 3076433988313860863507395564338778682225688217952791415434325789583931913610982530906796368596514394360162038184018248434224138123202319360022667809255440946830368468307349707286231801485343852706247734954566487251124440193546704101425288241706564008659523601268490963715359492597548017856684398219905860649296817880978728343833356)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 120318751686884876154392610122904071794814785521796056988630610384637631987720 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14909
  rw [show get s22 14909 = 120318751686884876154392610122904071794814785521796056988630610384637631987720 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 120318751686884876154392610122904071794814785521796056988630610384637631987720)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b27 : f 27 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b96 : f 96 = true)
    (b104 : f 104 = false)
    (b106 : f 106 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 120318751686884876154392610122904071794814785521796056988630610384637631987720 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (120318751686884876154392610122904071794814785521796056988630610384637631987720 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=41 ∨ z.val=55 ∨ z.val=65 ∨ z.val=76 ∨ z.val=78 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=145 ∨ z.val=155 ∨ z.val=168 ∨ z.val=193 ∨ z.val=208 ∨ z.val=212 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=249 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b20,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b72,b77,b84,b96,b104,b106,b112,b113,b120,b124,b125,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b104 : total t p u 104 = false := by
    have eq : total t p u 104 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j14.mp (eq.mp z))
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b13 b20 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b72 b77 b84 b96 b104 b106 b112 b113 b120 b124 b125 b128
