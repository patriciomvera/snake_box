import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72018749874179))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 4276485) (.fork (leaf 21441080778755) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4309261)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 17044108140551)))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 688339998553290462583100424198) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 4227353) (leaf 4260121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 15944730714125)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 723006552590849304252500951044) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4358437)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 58827831877675) (leaf 94015425191979)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4358443) (leaf 59926403964965)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 53, 85] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4374829) (.fork (leaf 25841409253391) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 35737953542169))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 35738222026797) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672689)) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (.fork (leaf 106107234656313) (leaf 106107234656305)) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623537))))) (.fork (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (leaf 52232238784527)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026216531)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 48934106603603) (leaf 4342099)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 65426781003799)))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4391255) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 68725718605909) (leaf 68725718556701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 69825364418639)) (.fork (leaf 866625127531766708720460546078) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4342111)) (.fork (leaf 4391263) (.fork (leaf 4366867) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 55531981545509)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4276581)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4260199)) (.fork (leaf 66527500755017) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4260201) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 901291679355675726399020826668)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 4334095))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 38, 22, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 66528440279127) (leaf 69826975260759)) (.fork (leaf 69826975162455) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 70926621139061) (.fork (leaf 66528440393833) (leaf 70926621139049)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4391293) (.fork (leaf 69827243728991) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 70927023841345) (leaf 70927023808577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 76425118900227))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 4596271) (.fork (leaf 77524764762243) (leaf 81922811273347)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4424073) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538761) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488007) (leaf 118209782210711)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 1005271995260933923337441165334) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4522391) (leaf 84122774184073)) (.fork (leaf 119307280507017) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4571549) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 4538783))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1039938548117874121592288608292)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506021) (leaf 4555173)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1054795642494554958595752017962) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4555179) (leaf 131404458745999)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 4407731)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555187) (leaf 103915996995733)) (.fork (leaf 134702859460787) (leaf 134702322573461))) (.fork (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 138001394393243)) (.fork (leaf 105015911276699) (.fork (leaf 138001260044443) (leaf 106115557187765)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691192385))))) (.fork (.fork (.fork (leaf 141300197744705) (leaf 106115557171265)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288539201)))) (.fork (.fork (leaf 141300197695553) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 120410282221643) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 1138976170883411369896697168012) (leaf 123709890896077)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057660109) (leaf 4440525)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 131406606491791) (leaf 123709085573325)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 123709890961621) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4538841) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123710025212121)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4555241) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 132507057873101)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905775456441) (.fork (leaf 136905641238745) (leaf 136904835801273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229307) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4489723)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310388959) (leaf 140204310257855)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 141304359002305) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1613893) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 22 (by decide)),⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1744981) (leaf 1761367))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111611906449451) (leaf 138000185909291)) (.fork (leaf 138002333392971) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 1597451) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 20 36 (by decide)),(uniqueC h sub rfl (by decide) 20 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 36 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 21 0 (by decide)),(jointC h 4 1 21 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 9663832080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 117657408552976) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 10200743955)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 21 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12215017526) (.fork (leaf 1204291) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 16912449555) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (leaf 17046855806) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 0 19 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 0 21 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 0 22 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 0 61 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 13087473688) (leaf 117657945423896))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 1597475) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 21 0 (by decide)),(jointC h 16 1 21 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 32 1 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 117659287601196) (leaf 136350985551916)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 21 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 19 0 62 0 (by decide)),(jointC h 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 26 0 (by decide)),(jointC h 21 0 32 0 (by decide))⟩,⟨(jointC h 21 0 32 1 (by decide)),⟨(jointC h 21 0 42 0 (by decide)),(jointC h 21 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 117659421818926)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 117659958689846)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))))) :=
  ⟨⟨⟨⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726)))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 3088395)))) (.fork (.fork (leaf 3088523) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3596427) (leaf 3678347)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 23019520016) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 29461970960)))) (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2301971)) (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465811)))) (.fork (.fork (leaf 2482195) (leaf 2629779)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3940499)))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20335231000)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 23019585560)) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (.fork (leaf 26911899672) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 32280608792))))) (.fork (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 34293874712) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2695331) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 42 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088547) (leaf 3121187)) (.fork (leaf 3137571) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (.fork (leaf 18858967080) (leaf 20201144360)))) (.fork (.fork (leaf 20335362088) (leaf 22080192552)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 25301418024)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 0 62 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 34159788072) (leaf 34294005800)) (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 20335394860)))) (.fork (.fork (leaf 22080225324) (leaf 22885531692)) (.fork (leaf 23019749420) (.fork (leaf 25301450796) (leaf 25569886252)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 21 0 11 0 (by decide)),⟨(endpointC h 21 0 19 0 (by decide)),(endpointC h 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 21 0 35 0 (by decide)),(endpointC h 21 0 41 0 (by decide))⟩,⟨(endpointC h 21 0 42 0 (by decide)),⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 21 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704103980) (leaf 26912063532)) (.fork (leaf 27448934444) (leaf 27851587628))) (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 30938595372) (.fork (leaf 32280772652) (leaf 33354514476))))) (.fork (.fork (.fork (leaf 33891385388) (leaf 34159820844)) (.fork (leaf 34294038572) (.fork (leaf 18859016238) (leaf 19932758062)))) (.fork (.fork (leaf 20201193518) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22482894894) (leaf 23019765806)))))) :=
  ⟨⟨⟨⟨(endpointC h 21 0 62 0 (by decide)),(endpointC h 21 0 7 1 (by decide))⟩,⟨(endpointC h 21 0 11 1 (by decide)),(endpointC h 21 0 14 1 (by decide))⟩⟩,⟨⟨(endpointC h 21 0 26 1 (by decide)),(endpointC h 21 0 31 1 (by decide))⟩,⟨(endpointC h 21 0 37 1 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 59 1 (by decide)),(endpointC h 21 0 61 1 (by decide))⟩,⟨(endpointC h 21 0 62 1 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 21 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 25704120366) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 29462216750) (.fork (leaf 30133305390) (leaf 31609700398))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 32280854582)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 26 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2810051)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (leaf 3137603)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3596483)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 1 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 1 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071619))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 18859343958))))) (.fork (.fork (.fork (leaf 19933085782) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 29328326742)))) (.fork (.fork (leaf 29462544470) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 33891729494)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 26 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20336017528) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23020372088) (.fork (leaf 23959896184) (leaf 25570508920))))) (.fork (.fork (.fork (leaf 26912686200) (leaf 27449557112)) (.fork (leaf 28925952120) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),⟨(endpointC h 59 0 49 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩,⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17517478012) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20201832572))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 34294694012)) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958)))) (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 23020421246) (.fork (leaf 25302122622) (leaf 25570558078))))) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩,⟨(endpointC h 62 0 11 0 (by decide)),⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩,⟨(endpointC h 62 0 42 0 (by decide)),⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩,⟨(endpointC h 62 0 25 1 (by decide)),⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72018749874179))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 4276485) (.fork (leaf 21441080778755) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4309261)) (.fork (leaf 43433863536647) (.fork (leaf 668530539777937239348428750854) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 17044108140551)))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 688339998553290462583100424198) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 31337759301653) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 4227353) (leaf 4260121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 15944730714125)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 723006552590849304252500951044) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4358437)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 58827831877675) (leaf 94015425191979)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4358443) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238556284191588364)) (.fork (leaf 742816011366184511439194325004) (.fork (leaf 742816011366238556284191588388) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4374829) (.fork (leaf 25841409253391) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4374831))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 35737953542169))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 35738222026797) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672701)))))) (.fork (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672689)) (.fork (leaf 106107234672673) (leaf 106111529656383))) (.fork (.fork (leaf 106107234656313) (leaf 106107234656305)) (.fork (leaf 106107234656289) (.fork (leaf 106111529656381) (leaf 106107234623537))))) (.fork (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4399639) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (leaf 52232238784527)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026216531)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 48934106603603) (leaf 4342099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (.fork (leaf 64327135158293) (leaf 51132995510293)) (.fork (leaf 64327135043605) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 65426781003799)))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4391255) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 67626206978075) (leaf 52232909840411)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 68725718605909) (leaf 68725718556701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 69825364418639)) (.fork (leaf 866625127531766708720460546078) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4342111)) (.fork (leaf 4391263) (.fork (leaf 4366867) (leaf 124802288148579))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4276581)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4260199)) (.fork (leaf 66527500755017) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4260201) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 901291679355675726399020826668)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 61030076637231) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 4334095))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 66528440393843) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 66528440279127) (leaf 69826975260759)) (.fork (leaf 69826975162455) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 70926621139061) (.fork (leaf 66528440393833) (leaf 70926621139049)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4391293) (.fork (leaf 69827243728991) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 70927023841345) (leaf 70927023808577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 76425118900227))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 4596271) (.fork (leaf 77524764762243) (leaf 81922811273347)))))) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4424073) (leaf 4456841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538761) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 114912723607693) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488007) (leaf 118209782210711)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 1005271995260933923337441165334) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4522391) (leaf 84122774184073)) (.fork (leaf 119307280507017) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4571549) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (leaf 4538783))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1039938548117874121592288608292)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4506021) (leaf 4555173)) (.fork (leaf 100617059360903) (.fork (leaf 1044890913106860332580175134758) (leaf 1044890912811712427400822308902)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1054795642494554958595752017962) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4555179) (leaf 131404458745999)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974805312646807699506) (leaf 4407731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555187) (leaf 103915996995733)) (.fork (leaf 134702859460787) (leaf 134702322573461))) (.fork (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 138001394393243)) (.fork (leaf 105015911276699) (.fork (leaf 138001260044443) (leaf 106115557187765)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 106115691421761) (.fork (leaf 106115691388993) (leaf 106115691192385))))) (.fork (.fork (.fork (leaf 141300197744705) (leaf 106115557171265)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288539201)))) (.fork (.fork (leaf 141300197695553) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 120410282221643) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 1138976170883411369896697168012) (leaf 123709890896077))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057660109) (leaf 4440525)) (.fork (leaf 4506061) (leaf 4538829))) (.fork (.fork (leaf 131406606491791) (leaf 123709085573325)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 123709890961621) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930329) (leaf 1168690358493065901385463300184))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4538841) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4587999) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4555241) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 132507057873101)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4522487) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905775456441) (.fork (leaf 136905641238745) (leaf 136904835801273))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459))))) (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 139105067229307) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))))) (.fork (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4489723)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310388959) (leaf 140204310257855)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 141304359002305) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (.fork (leaf 1466419) (leaf 1482805)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1613893) (leaf 1695823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1744981) (leaf 1761367))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 111611906449451) (leaf 138000185909291)) (.fork (leaf 138002333392971) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (leaf 1597451) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 9663832080))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 117657408552976) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12215017526) (.fork (leaf 1204291) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 16912449555) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (leaf 17046855806) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 13087473688) (leaf 117657945423896))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12215148598)))) (.fork (.fork (leaf 1597475) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 117659287601196) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 117659421818926)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 117659958689846)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 14362894422) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292)))))) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726)))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (.fork (leaf 2301963) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 3088395)))) (.fork (.fork (leaf 3088523) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3596427) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 23019520016) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 29461970960)))) (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440)))))) (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2301971)) (.fork (leaf 2433043) (.fork (leaf 2433171) (leaf 2465811)))) (.fork (.fork (leaf 2482195) (leaf 2629779)) (.fork (leaf 3088403) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3940499)))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20335231000))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 23019585560)) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (.fork (leaf 26911899672) (leaf 29327818776)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 32280608792))))) (.fork (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 34293874712) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2465827)) (.fork (leaf 2482211) (.fork (leaf 2695331) (leaf 3088419)))))) (.fork (.fork (.fork (.fork (leaf 3088547) (leaf 3121187)) (.fork (leaf 3137571) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 4169891) (.fork (leaf 18858967080) (leaf 20201144360)))) (.fork (.fork (leaf 20335362088) (leaf 22080192552)) (.fork (leaf 22885498920) (.fork (leaf 23019716648) (leaf 25301418024))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26912030760) (leaf 27448901672))) (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 34159788072) (leaf 34294005800)) (.fork (leaf 18858999852) (.fork (leaf 19932741676) (leaf 20335394860)))) (.fork (.fork (leaf 22080225324) (leaf 22885531692)) (.fork (leaf 23019749420) (.fork (leaf 25301450796) (leaf 25569886252)))))) (.fork (.fork (.fork (.fork (leaf 25704103980) (leaf 26912063532)) (.fork (leaf 27448934444) (leaf 27851587628))) (.fork (.fork (leaf 29462200364) (leaf 30133289004)) (.fork (leaf 30938595372) (.fork (leaf 32280772652) (leaf 33354514476))))) (.fork (.fork (.fork (leaf 33891385388) (leaf 34159820844)) (.fork (leaf 34294038572) (.fork (leaf 18859016238) (leaf 19932758062)))) (.fork (.fork (leaf 20201193518) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22482894894) (leaf 23019765806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 25704120366) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 29327999022)) (.fork (leaf 29462216750) (.fork (leaf 30133305390) (leaf 31609700398))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 32280854582)))))) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2433219)))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2810051)) (.fork (leaf 3088451) (.fork (leaf 3088579) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (leaf 3137603)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3596483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3776707)) (.fork (leaf 3940547) (leaf 4071619))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 18859343958))))) (.fork (.fork (.fork (leaf 19933085782) (leaf 25301794902)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 29328326742)))) (.fork (.fork (leaf 29462544470) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 33891729494)))))) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20336017528) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (leaf 22483501176)) (.fork (leaf 23020372088) (.fork (leaf 23959896184) (leaf 25570508920))))) (.fork (.fork (.fork (leaf 26912686200) (leaf 27449557112)) (.fork (leaf 28925952120) (.fork (leaf 29462823032) (leaf 30133911672)))) (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 34294661240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17517478012) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20201832572))) (.fork (.fork (leaf 22080880764) (leaf 22483533948)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))))) (.fork (.fork (.fork (.fork (leaf 33892040828) (leaf 34294694012)) (.fork (leaf 18859671678) (.fork (leaf 19933413502) (leaf 20201848958)))) (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 23020421246) (.fork (leaf 25302122622) (leaf 25570558078))))) (.fork (.fork (.fork (leaf 26912735358) (leaf 27449606270)) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2795589178279578608743152335584827031729545696354209435652,285803329829589708179498105145958797318,42512821916204311943080085215842349,319035490701483669138864181300555681838,249914985269416724659593102111327424586,24016036961624486269438030772441183,334986145461851586930232759772161773838,186104251976621770942652866670885540115,43242988661935772078342186262139175,32886730854116157514563312765433374896712696566058,41657524977320113908159717963498964063937754140974,22717160465125501428487556505538866,43162096766047774152942870219264307,329669314667782341296265542130132848948,138792112437,45110475893359959425771834543509824,140940972353,484807885930895959371387202,139867361605,265862476033365630199739766799394672968,45515906152365159449172146427662666,43650142401897039155247632450916683,146314006860,43812540278438790198256112732475725,43567507215594198805125342282715471,143085310288,3347527697054309484932488565076,265862476152228425857607645678338052438,148458934615,145240330584,147384406361,109266309466,4318229862674610502618921439579,42837716812101885105776616469959004,35375028240458303131217322478014818,319035490404370804974719485047160705386,24016036927774563320228413881651563,42350800381901707335984980167823724,42918232394773811676058716882440558,184774861394688238846486656378275467632,249914984625692740376979467482219417978,260544914765501623202735288298351202698,13651314863360746814326939944238912737340331255135203527937349957862943462200215147744545097650576,265862475864986437616253342092771201426,138793685403,249914985269416724659593033935431438751,7449845746564477184027582102496143757279014922000298318729642663224181153047059397026808790098968808029426080,8550725082513651891784859292797129114730272884069981058306350934420871396738543142417317514875448171409445283,864610103516365437095753382064009569825902210357515703092072189587954372705527394450180812674337260179876,918363977328632750084889707690523770422706818802066689543959477416019659340385261601065325491671968256421,909404998359921531253366963286328579935745215791648036875693738511836205294600076754317641575680587600294,309095714152551726108216340112253032151920385586548486229261712850882385173871053048849800867410390570260325424697767,314022468287948720343602838864970743296488075432817401100022509684888817882809249337870522139772147222679272028639656,21073691117280263512512876183403235975862929931842684107254860999381886543400969137761301588917684692644471967831101652079017,82160985365846323783935298185273523361524534384575722033287603,40242836246227191659959081829175733,904925508875565921837605598490401125628962422923513913190714035852076113163371709430058713693263703314870,145237709239,30506655569610208934367595385622970,145237971387,133428187581,146312434110,30507200271690417942902501638148544,149533659585,186107578935543724132006104037534732739,227315349923168087008782106565758620101,137186808263,291121621600902208966333579933303640521,1644372681581184756166685124323950216024525,338973910638288843731310175021873172943,972117851174340037207037900885760910537477655861036353821071517504915638950885279999325157138733331911120,34888270203713845317000629931151826,40242836246231619455138262181908947,265862475865004573717246924568182395348,196739374185465904240951760203689398742,196739374185465904240987789000708428248,249914984615784381850354494976449843676,146311647709,11419310132294056478855093924880294710486897120,196739374185455022727911539234283033058,33103031866897103370584529874162148,148457951717,30507200271690417996945696361288167,329669314529127012709926804134576001512,196739374185465904240951760208252801513,196739374185465904240987789005271831018,319035409274733600474593113404538360299,1211770538553925089732156935552118432934757262428886381001570500237342112738452340984216824131436363125229,13381498025389796025153138295157283180528407023,319035490681676628510171989515533554160,1238647475460058740258846242918939764272217008395702175420370369448907615192614272328787354050695648514546,26612502229794678671862617197515252,1214010283296102893942714377832686877212878907926121030536470489338305904609632501929597701624707970241013,147387617782,186107578291787098114609321638642323962,24502240267035117713557344344019452,148461097469,149534315006,145775170047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1084619704599592439710706514355231197110266508725399376190046278946321243222803441180085137067906768636086897389106671497589901061389732915530783392991564681568080298788167922463802832297031305265559300671346002273405558774794453409418543359381874948259257985159057185799538103872746361949959352866337010613603895264636841749983933333976229947994804465267092197608520913780560066566365215427594606882808372602103107081633782934811145718935073777937410723316385552410862840241536065563392464615676413446026023334485357327182367363338517931713956945559231345483676086713500297090633791556431787797121573293199483481420071146274582590777337361458636488163749681385550406856523544538578165389678425672126519746655905993968354946336245492195312865944850138661777337038678365797917166333095416980430379660343008142107518791824056431233265422330525108517964841600679113262153144986294384794800254081166790995836836702914112474801365195841003594710704433594643677717213038231714557267586963507858540009879948898135757777595356304376834263354078492062271383972409135813856868425418415005776257917572871772004031576145445143075673414207647136884249450429130821455811939210344862820782087665330144224466484657725709232294552380873356844056183860538777101606188768586783293072727253567565135744948088412732725468722514102304704142275370992330077411111923431731126781710402596772432859999548005954397050474994116057905848256756205152763520341125347003472468280210155069969031417310279480788129155664125136387745214380030128882343416064450762107322742357250391251633624941533973326186739827389731737124071407506414091053993354480756979141063915445361980113565892158566361222635986835553700456412212393330237756789768239293542254032531086073057723265973980071440938205437216495577475170404851306251399313025430820720010782554166584618903432466583408399024008665937680777421959351501353447634665025484594571970855659021031152424554275459356920944605531519575337855602316363603995159564530671212003083174608591669992504667210803795228537783206440660606754319142417125675232975794016874452995841530593587803791535168507563394478070664106688720876771763163345898849140220447610842605215712215485347972958299172452201725346367621973852210583521685426234909870035838016068865013017494608624319579499044055977673749631277386986024997445059649618411233735931263950034097805476927106591536268778619906860375543377357763461588124786104284247538252626354467200638586798023002958582512386145883202348946380817218090864159892899221067341874448203076391355315855171063786709236023065258246409747267716541846864551907672556752348223776453005416891796353270782144210187644039596722665619013729526119676102386247704400334452039843722556469783904993158870075949066521408528807236538235255414450236786530241523809048186071864351078128451467288891317527336588453287982922108978574202264598183463566448032132468968546675689124956005919682193699889412373881302938466286121369967081136975293526830779565243878087195222173205748552036781945490303660075443011153928832805665476113148284045134693438948649682568629042206695315586576670337698710287164236707103637234062682440150510988651689874310362771447183527576846479265511688276281394013576705236503375826032340498669313671491956632280133551379987035330195539261468019758475890671009531418)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [41297521487585983065686653573009921,38944762012252738341072510657761795,24016036887874255726649669692133892,41459780822450720185048641448710661,2700651024622608480868969384942470551835142,45516262685145530513867681840501257,265862475864986437616289366491743654413,147384472078,2674006099871630507778622296593,265862476152207871757418897952702206482,11285489357459730314209831646181023540432605720,30505982130226771147785024806064667,42837340469862738669863241236419105,43486615319706200879726026239840807,1227448751749169731141816742408969080803493897420448325360157973349022937563247472063626419563153750233645,1236407730717880947984046511531242857915980479409386923499757929752878105047968115845149929536240178696752,45434994447018386152554990564086323,138791064116,138790015541,138792374838,138792636983,41944676733798531495709248820711992,41944914447302065171209562179834425,41945152189828673927506035142103610,139863691835,139864478268,139864740413,139866051134,139866837567,42269195287456958222492404841288256,42269433000960491897992718200410689,42269670743487100654289191162679874,145236660803,145239282244,145237447237,145239020102,145237840455,145238626888,145238889033,1211770538553925101667914646444989970856642378939805778615858049642276394464986345445960277110252500423242,43893531317140859200334999466349131,146311123532,146310599245,1220729517522636306574386704674392210047243844417824979141170456641197280223172984765740334104522791588431,1220729517522636318510144415567263747969128960928744376755458006046131561949706989227483787083338928886352,44218049870799285927118155486925393,140938351186,140937826899,42593713841115384949275560861864534,42594189297145527381072347183256151,142012093016,142012289625,142011175514,142012027483,142013141596,42918707850803954107855503203832413,143086883423,143086948960,143087211105,143087604322,43242750948432238402841872903017059,144159052388,144159576677,144159707750,144159773287,43567269502090665129625028923593320,147384865385,147386569322,147385389675,147384341100,147386372717,147387093614,1229688496491347523416616473796665987159730426406763577280770413045052447707893628547263844077609220051567,44542568424457712653901311507501680,148457886321,148458607218,148461032051,148458803828,148459917941,148460835446,44867086978116139380684467528077943,149534052984,149531693689,149531431546,1247606454428769957101076012041213541384703590384640773559970325852762782677334916110310864023782076977788,1247606454428769969036833722934085079306588706895560171174257875257697064403868920572054317002598214275709,1256565433397481173943305781163487318497190172373579371699570282256617950162055559891834373996868505440894,41864200768830801872999792976761472,42594367514562262008261894023058049,167493437809288859307717168816780907138,43243424431337890851080237217976963,42513198258443458378993460449383044,10385257331520041161886863639712389,115653220870808533282548192456005915270,164834657259547664938235198895631110791,42595318310551499359806877611463304,164842770223450787612399675505003074185,42189689927937241304551167257416330,43812183745658419133560577319637643,44217831937731452542039522345357964,45191407408165212963735842744898189,147559723867023382816627316339329929870,44137058832097216925039268753052303,44461577385755643651822424773628560,44786095939414070378605580794204817,45110614493072497105388736814781074,20771099043283620086169228716380819,20771118853951321331077884498940565,170156843362579415745898321648043168406,170161792300235686138410081366589772439,170156843362579415745898352436516950680,170161305522405198498319906632558711449,170161630040958856925046689788579418778,170156843362579415745898339242377220763,170156843362579415745898348038470374044,972117851174340038203627094476034515480389727561699752274260391931056611790932796321474938042731148612254,909404998359921531253366955871111298495973501220739540860552082913108050909064867801124119885128028131999,22718210241905592385379408646771360,31804799165710647363615147497198242,30506655569610208934435771281085091,30506655569610208934367595385098916,22554574302002168114535991966012069,4654951975344502349295367426726,4991683760158820860556136420007,4991683760158820886948710453928,4654951976229964090230272889513,4991683760158784831759117456042,4991683760158820886944415486635,4040897443361007893925282976428,4040897443361007893925283369645,4734189810298395324043813130926,4654922961124831598195174478511,3763492480381300689683561190065,40891863459698680045194428683129522,4318229862674610502622679536307,4318162162238362223233834029748,4318229862674610502622680060597,4318229862084260642467617575606,4040897443361007893924746105527,4040858754192879256252285457080,3704068939906147500674023887545,3466384448821147227396076671675,3783299521305050712456902415036,5051104882929962842485103203005,4258801487528998338447463879358,2990996125904086208419263091392,2990996125904086208418188563137,285803329859300269122347231743537779394,4892646137688395506226247963332,22717160450618391376939224295740101,3387146613719590219267166638790,3387146614605033934805225116359,3387146614605051960198850876104,3387117599499919468166973690569,2773092081736095763897082188490,264533085590115235525574396691014423244,2773092081736095763896545317581,3367337155239348876812875338446,3367337155829698736967937299151,2891948832027175977058364953296,2911758290802637286683556647633,2753282622960706511864854680274,2753243933792595895187973280467,3367337155829698736967938872020,3387146614605051960202073674453,198068764460375793728817864608751653590,3565412400770423373424913289943,3605016810178294777413279027928,3307908780684086572791647113945,3307908778618033211142551573210,3307908780684068547398021354203,3307908780684086572792720855772,304412197529351250052039954364388152029,3882421773157893877671758271198,3882421773158037992859834127071,2654235326722504952678078092002,2911758290802529200292499755747,4833217761362263787724288037604,219339008541363719832000028015075627749,3723878398533908730527935632102,3723878398533908756916214698727,4674761433972263605541853205224,3723878398533872701730916668137,5031297842006212819711761978090,2990938095398691344568707125996,2990996123838032846769093022445,2990996125904086208419262305006,283144549279838837827711850011837141743,35375028240459041073037864898007792,319035409274728764623614601508596749041,200729086443508504259230918422594786034,3723878398533854687332407186163,30506001937267399695828636403503860,33103031856013376667035917302731509,24016036887874255690620872673104630,3723878398533908730527130325751,38944762012252295511121753501864696,27747237664542397488160250478138105,1633483645677465335101701434026762185347834,32291636424574613711617968346075899,2177945402285968904206640183897930548646652,35375028234414411902907121228452606,271180605188872149213038052640083809024,22717497184816186673604562641916675,1227448751749169731141816779464247440332643719122962939298758711595883676343093845075391661357568440668933,27747534802792970719015794819928839,34888270207340622775844516380742411,346274035325044440280446625911520170765,16876708003264511321536722106848016,41216391921714895419078755432960785,170160981429739182098168043883706716947,2532113324055598630829616905299734548144079286605260492968357965459918814041718356888102663846261882877834725178779112212,3836087548218650282393803440915119821295817494,41378651200962255605637966211027735,329669071140206929202052464347744572185,329669233399483758415451884722773824282,82973918249294894906542084576549574856565927489062369831009376729993956674767663014600768034972256747313716269851,463035414252748766247490334,13630809339458528983141885960885025,5620435763430931010193567583939150291674403619,55639722121949175288617,41472622673340239647531,291121621571191647875874471949029282606,169496691524501850193291491125412729651,32688935529758094538811727428121835529302147132619389282935631155489248057,5051103672675887547364136162106,199398154735197429860928588432487322428,40891873363221060489675871934518077,138078580058047380145518678399860161001265442209679726507718459059598477966595900521014473530699944769,135891329333264368221146176172742539635912272778786514071292688453188524967396524597790960353676890947,11330123519617449889640459698842352309521945415,210378476503834568347128648,471342678669130975854173126450820858784991299512947127220377484185426857136971,16815698448429446380224534760488753492738020178,291120891374731728843041253739219063635,15659525655501925509137795014300503,2773168248785530329362929554264,16815698448429446380224534760488786478623724382,35536663516926800193909147859358559,291386395800548196677456737,291121621571191648023484453335724659554,1043789682924029772941465432745090982784592795215813258528408836676861718386204568342648549697625556259687,40891873363221060489675871935501160,369546073332454777291742920949313377130,40891873370475058129221416012977003,947480658976944192886378746445042008116403093755197735883371786323614671939193349429273279925386723464044,34238985495088146722386423364817773,37731410419009381002357200450302715075785889190902081363827647245269571483313584457496173441751844537602476086129,41378651200962698327495735240266610,33103031893493619390405524838421363,38133366589275865827005862751867765,1311104360812730240879346660018182486310669869004362615,19960139378827648578792758921859962,44706482361500776380040327500172241557309630690267925455203592238793475364382727686654844065747396999733725183324121868014462,2052698894058695823760063298294706249765759,32291804823107943934244923040174976,7224068506856297345,34238985495089327314007140776121218,37731410419007740564313613191359420874108963147724876808437552840941017408978730760665218797409663489646287917956,35537218121318102842157424604058501,168832401381554651715684046042964956039,40891873363220617767842298336121737,41216391921714747845126165756547980,271180037271510610083430685961946895245,111831571360651237053048651674448704617027409038961177270609211782679041976203389442332315406423298959,19148843016445345784024781799429010,34076706411218009645000869032334227,22635822791122141252111465596425108,3836087548219055970208420950206956899867399061,40891873363220765539929082092589974,149091008780065036875210723805539438836380535886743,264537061606031335744268153004509729690,41216391921714895509150751201825691,139172205420438886107704929513418971683942026925126332725931344362803454466195588482626230119211471773,10973295250920563293667903035651091672306750381,24086198773169456514959445136478316150351827889,4398428751057270292943449578814755830570525771855086185914319592172574290345267597612458636980750341645442758878194832306,30587577290922746492262432213406643,295172401563753223555181827537964077688393516082011269608155796203991878818316738428030267471128382724702235799097230138655904693,39025891684520515013292452294071223,871577492225659059372849992634,167496845224435240850021979135115989948,169927248696635096954930968069861566026720980029946968154620121371000677535388296306873562349895818583458908459942046126804833213,40242836246230734011422724123431870,291120890849837896859928585356377985983,12677689149414903410617085154003749352635730889955004748736,44420084001860984345540,308312834365859947315860421,170161387176961622571128530282550268872,6277679483068643312983147776384533787120020735847868404682,35537307324328882912408855878767563,4460508412449091100293974130459481088507089869,299346595179143709716464998166712904700255192815342542,20121873694116767672762243749450704,39674790119581311752153971198858193,315253780981574839798325203810910952743976457401903779233431301943775953741817883701196777545378163853795279510180819,1211771632513100656170542153449546894925633338308373090291603941422516863265754039500766493450866759570389,44715231907040337171417,55635704398676391728093,2052663662457508831772698555000228262548448,36601366995458328400867,30505982130226771093697846395573220,1959753451998507146710214555089902178358135448257491325820208884781312276078663625359804077030,893726785164676891833000131711399345441483601821566147045772047900483667030869486740132220086868152685545,167496683272188095479549585862881055722,16815698448433340652427142258928121605387293675,319035247015451934377179498607323124716,164838389539899928650383821837029544943,24340595100350540825506837190480880,21743495796511498496151558281073649,880288316711610066569655478027988679772753728838158249836372113294700915803788521067846955127238509990898,127415732774731193542821334349662684193126048927153805647153986584700003102699960998847096668178355188,348265037206907844846912664000298030070,1236408824677056502486977560545686923666469940817162168402764826201202111872929821056186537796108645045240,1227448751749169731141816779462437636785122936990791327980195473330130321407156865420080437364955088950267,309095714152542767129247608522564179992628584657380181457505547883076811381137463631928892855515249078211671967142908,152295709769136959110941616569102182532542566833268721552310349647745669177184692711644467825511764990,41378641286560870842098582277297151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6029769129908266201293808584130480402500596499484972116479548971386134564129293491683331392857316506555284512721647941436915126824646534479747623276204816110189716899008914721032250964210685156745658007466435300370790180156847104980326343608350373912461789961139014757580596481925227501863892557168252461557475336499778453234662193145197393225310798372794380237112478280638142334097215702545810870673299824549070751599179484224981358955024464533499506548850579637492375485156476657099746047146221356708463356887044089071817436985783255286393349460163399356498070150310918767119705067058448168635108886780434106807553544137056585357299979050520153527207615865234377669808021542469842466461423593676559240391935116089162090694895132276426181407156854221278946478923313285728247388293065192362445912086310626395545779278006351839045429435452703510469067525923734909085118529680704474085511721761428479935235033069741921032555626926218449980790756584194567078294193319333634175480177060899799389411022314782316705223679565308021293211826633356531542503588763340191432546360727851223011270874655415611283009094272928737901956274557023585301122257437928540632274802192349604363983180252629761657419749517545268934642630036482088072824240909632225737544831247203963405260696679944729734613974531609204959540835130544463179836965360358330867364118205921706778820113701462628226818490850963704693556201302382888586956502462602651446495910601099091146028028628946769719161883362519821108017186124639283817763201737532295013636153236523096939360734842511291873460583361492018085462255955300842285596119824939477170581813590201479756697348499164706863435982915045060695414695275376716506445216671364551811493662840148152010108668427490783278960284572808733351405835640017005225053098230579151415005530615351360572318570851913817859975224849152517038518446870645151868341635458961488840699995717330175202057700516165526139795134894798688553249842486542722105437876804811462738693321737798257075456874929211285439267144992982831917854337260382582739885665719727874042513958145855736246270246745409760153880659946426817980009725413449729180938330108894505060547093382335555939594193285841172298167034986663742086516475161044690951868551200859494020376581001106352204212471506920844025246015998808343784905903875215066093130273636394886423700615228471867865725458958636287015949762910480971448194910790501282078152955111675399234409547909166888215814179590028286973272980185223527512777940396901871240063069702352937726930476179828885624248741428365280326060890901989355822303303372764508587363726904527548534986940047070203832152107869865472941782118077062563290124529459751572524163410729493517082468284990957194223619933329173192209871508782788135665472181632487051251400886831946741099190332619514864684318178635243546826906952382331719192538045786165737000364829442418065786326416726282592374985452049124626263258912556324777005112621158802061847535956014036495245806745832896924524343711151233050583405171069415604077253118883129710555425444093523935412354379897696602803676991718476131335034819189977773389053155156939852273660827395189736661174426246005499765207824332904947166080386996497606030381897195340217246166688881958065242673297560977519068968369745170807224292343384791179811987937979708021436418218241494048354055630276030937075592619947038351952404626666758524516005927879087420866353364967574366818798949456522648116130809562688467694417713712835217519489666833337000826562732564928671676511200332895702783054202084745856983479974622024219163253673443908512145348129292660144794407271883792501101486317048716234548490377993075813156661920780993229133489385438450519376006744421959602269534934442212419612586703278784807554970798705757590975286319668778589241241877696427559651238707692774811188759834581899591393302187115388992139225103160914718627773681702572310230502624475200575020451486541318280566442371699185697582318011380868852583814190783155236127181818891522560214845782954818814148496498292885690926781922716252615339632387635746789465425166101476667034083892009796136618953082617900106191297616002622532769821961613834088922045656938082628483539643036559161104663207632123104248134205082888834462262319479030620161027920538056444732239230484750776852974537109)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763624253738522689211404784640,218009618266480426269533672886963016705,34076706411218009645000873595737090,338973910638286424698899137072767669251,3783414369405650202001242264580,380176407275923842260080016913644009504578146004177928,319035490404372015228848794768568751118,30830530399283615123786943664919567,30992789678531418158304720286848016,30992789678531418158289324976575505,252563705030937420756178438757539025941,291121621600898582188874762438353556502,227305614386365374835544676479433085975,249910522426246831590897836140957570072,227307967393471033211458754418721002522,1377623212093587274734824310552250469323803,893726785164676901779464859907132188549121982740096994116252159206361507810803741183457977432226778321948,170161387176961622571128486302084502559,329669071140206931710809658372243592224,35374939030194263183035345489990693,295172401563753223555181827537964077688393515839155423284929006129939484596310245878298744441539873978979389050817549981649998895,337644682622688424011053025839210468401,353595011656118440685056017081438377011,329669314529118549048597859022709199926,1377623212093557549664262436495120904492088,2613538739664294948008883855871606810219577,40891873368057206742228921168335930,319035409274728763590578918982352376892,3763604910925408855148904453181,319035490404374433523083748017005663294,329669314647975301553089130066223830080,4991682551232749009157282829377,2943992392770128611808206880666444929203016771,6154882267792998118155890910144099388672193548376363832390,21824526406976074435153575544984647,1312278361630151985358878050153090410878027,319035490404374433523065733618496181328,1236408824677056502486674018535799781984971438777954235175503821533118573848735809899956145876854437844051,6154876281482291610777537947851024582776945037676667802709,2532113324055653674796127193844339019773200455618283762522550150251451805227273910840831680938213958697155772583227429975,20908427126315667595538077542984792560376354527529915956005374168838586357807229238211152678916447982493899505510939647022168,291120890849837898482719613321364575323,41216362200273177183299364752069724,30506011840789780032221487159350365,6154882267793176535007180240763900692871737602283646587999,30506655569609765996367835937412196,21806581508387439571322616597259939751689978990420571922244841074835548600380945238035567057677614483007106567874915822612168807557895279,289792069037106485732038583119149929615,319035409512424132498784145951800956264,102052336142539954041908563716643762164408726757334972428719466,5387822153402547616185897653611,562241828791708731268874776296250243482018923751175271910124685259551847426920242233920921358788966487419,169927248696635096954930968069861566026720980333503808475882916703806462492510618881109739772797088632541606959684463213872158076,2177966009133472012568690941952080027850109,329669233399483758267625693162247820670,2504626447310326682859390515786985742144895,265865153628366514163547994210773144963,265865153628366514163547994210236142983,32453915510862602247805089448629641,299839284158740540429899147,1176144145509725456322221967743816121652623,16876708003264511321536723452794258,1393924860826240670270822925940309957744019,95279608889940291816468665566033157597475600358246901820284141488864873732082947546583070413352983026390648678375970476546741999079835309466,2057531178862562478851099948133552330088605931153456265850743626350322578467303787256607151516,38483127561227397402931973958812535289483909553792757153370045684768003158586080170095008287602633143187409474973,120033761578587531708648199295981240904158465839244833897382207206192696450910910119772935377291580831,40242836246230733434821234062300576,1227449845708345285644747791423413146553983358828223570263164869797346944388209177274663027823022216582562,38944762012252738395109109116442020,5422347146567456165,3387146614605033941402294883751,2613538738690739287034784303171655326242217,460617562613519507898078636,269415772397458143863466829732639541073837354066744750,32886730854116157352294127580202540085207434892722,19216187475055816618956941394807531889866822224533521885623820170370848187,11330096293040006539402480719477573655202960828,170160738060645488230043681693063648701,319035409433195970132075746549423936958,2853011780385303424781479387309118018885055,1197407569992621785689112292567490223501408153194993089,329669314529127012709908721558024099266,30505982130226771093715440998553040,30505982130226771093715440998061521,319035409274727554664507030204398441938,4549711394572603867728902718383357571207632340,252563705030931376126954260425126843861,2744207168237486049064498741149582776047063,27747505066844585657968791237891544,30506011840789337310394512240809434,42920094367816433475779484060849628,3774540646489700454881276798432494819502846387959027299866612064163293,291121621571191648023484479724003726814,41378651200962255659681165497800159,343611360027678467343618696126251767265,41216362200273177183299364751840738,30505982130228837183121280275846627,2700651025271754541418013100800621973870052,11415517166027516488088164100912541540675039480058589793716704440312072839807486372571259479365110,41216362200273177273371357299480055,20203191568334677892432398184125946,4318229862674610502622675375611,1512192233759108986869284501524115428957578355260602134440794337187669893412143877743102712374550632476023784634896501563111189309756221690484223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 340484027651813918347941307488765433209896969118555083448031261805177229946456258605906049524091347077783875654137831846975479030798977990084543317048541552883393316975261183694772084602166881578750796752705732738532280227749840717924564837966359882039565668265582448027113965872468645640504604302305907655704632490163273458727658323111715618990241805617812799828825339982300044491803060696757300942123252431545230145278307925087659229874555553070165901520802828964382184675944988967668735773641079317254312183062367222369110462432031463578692509404632795155747986938667217926139065917922224926610445717583887366623285913108712637359171105660092039875573911822931179778814050256019590964083875040126132873067224192032804210008332451768653073784583215173117927817460139813213476134052329255769304757027531013844247809350514871563764552349125920163035763160399656034528209305201688590227995945171845059800305168759912785429043916160064355955249463797222699939756094215685333105842574379606277837054056194784537325531017235321399306254782680869928388250790134155862920248549714097027152016210804005141147434016732178343725583777792949679419158456007331663862052378022335487062045065302312345120165510995626623337985189787800349189652144114632373045707003152283404598321788533776744097321394657953203327123553961051977446290500743760504182491877643039267454402118254296563694447954193205243603290453640316332102486981620971180451935686122357499293109844298017235658258334403910796707189956853630904590845722616791126031047286960189697170893664780824679629757569748033196621740648896708740329789366273453272173441246912767556075109261754786555973710806612875389099500497788858778617843840262199890242664792781676861519449752257236544306870545671241838172047683669452961692841614761766392609007327846512809201989636890928032344116523821095951582442029654827397818508336928100148636259586589670149996157382643396988311289429998749705961438212189798035558487083955157976084038364991093758597988031190212824673791465887776088558319457126354158221678932153569283728844019950987174115778064316078251637786977167340759817280319273345366039373937175844351437344821134858000918223639773674291181107466059717093886037526940006843144606224554669347324635952753100458593124011448328322663743059257956400708269829893901351601460731165328320801585698590875928979158287664294424450354196252179727619999558999199966757435065394276835348465127079481083640446872972502586288035824628069489102040544348026612369489497335879459564370911473367366476355578126965768174351902641232893253440642257699922357738824500144520896862361468775658169106773379333978198105747075292426543238057992846718795884580987504598463628194001972905366984006378445050614137934877783709453114905578158863009883273688188744831258243132328574288712256986294125875891531690606926195164682471736087162906936728558310847605475223669039469412709498054222673662907715716422658868534367230926509622042183290488221675653755745994875846030900586874908717758967386140848063282073861776628377496985824829388614064499263337645302049539372389190630580855575480751583900804463426764488305325683254927393601904754248568912062214283879837805684206413971547993179816914503525180477255565405915027816239091829446)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38944762012252443229196128323900942,38944752108731390950257203954587151,40891873370475058345429382498850340,68633035741175382234918179753812009478418145138458468807697702011702871681479560547188865907795957428,30830530399283615249887734573471413,319035490404374432932787937660447495862,329669071140206928759114396404884707003,11062487347334487942603347811156493484757685948,30506011840789780320482652052035262,289792231365707957145383270091511174851,81963648875266512612133185930940307736200623289473341812381382,189066017205638352615683700005605399458550191902991082162060096814559097985818182688641968522815514999041755655216539892911777066235713820426,189069651399259830650136446624644839481225241453132932445153421246371530526204520632404787181169143032590131317139786946858379017018870863634,27747594209408632025608978745202473,309095714152542767129247608522564179992628584657380181457505547892056277440898531161372332467724091950977721511188348,309096766593216797810908272945550531635626305309415337449067937528121764292872929134483577479478728017944570761844617,5458375943586420618,6791441433288087435,15553678317227928899264754550876708116670728673571213050469878877421202419690644967159993175906191,2060145019929749903983484868497,1663917155695621200561049802642,1339513580434639072724848902932259241924499,34888101789465364883099027312449428,21905457970150020451226353882208149,23690844888787910067430565584410518,23853123972658047252902510973786007,22554891247294107817265478655645592,22554574305629388313263039729211289,198068764460375793728817864613315057563,304412197618497440433306697062836148124,21743495796512383939867094728939421,23853123972658047144816119916894110,219339008541363719832000028019639031711,283144549685900095822527267163457525664,5051103673118555361937637218209,3723874771756197643273661880226,38944613459448024149449728915937188,5031294214638314015085836277669,5199430377267353556949168986022,5199488416333533050810229987239,5278660957928441062175480715176,5516529224629542598112285497257,5556140887739887628072771786666,5348166961139943741889718917035,5397684562711358952885683885996,5149973232908904978650550704045,5110298694438806177156432041902,3387150244481545789673023674287,2052697564505547653836002778307406487197616,2052697564505547653836002778340392372901809,33103031893494947519934639596869554,4605885060914231079389306695593593148899644676623789228982864903072719687502964666447768950939828669108459443,250569294733582621066003219586406782900,2052697564506023028860735139029302324074421,41378641290187205579067108586395574,30506011840789780032221489575270327,3723878398533854649948206536633,18012661604861252785232826701584314,20445896999212123640973902074779579,20121338889511505961515810343229372,4697647407376391284537594477394108311704578802953217425936518552670428159560370358274839833494722019104135102,22123695086071403254826220979761826739582441407,149091008780065037605456717042326952270141921433538,32887667528986589827083353238847600211146114701251,173312598944797438870427427664975995051721317834124351698356749940564654070724854243188254056318837932727577804931137283771865028,2024938603241210701470804817119002279511782436854801285840565379160652477671090399957672794056,2073827466673238367541247513640827355377017678302783755855832749945157628865410480906074331081,1666420271406341150287558375958951723166723999569596505728604660074281368912743139669394855882,1788642429986410315463665117263514412829812103189552680766773087035544246898543342040398698443,27422946905149826026989548906584012,2654235326575021078678824130509,38944732301691795347797735627560910,329669071140214182314032084179932944335,43868905198128947791579461660182681552,2744202514559910711518225340364902214178769,490050477595868071202846282418960631699410,1520698310934886722276724148550368777266318410611955667,324943303491086413573424084582932996244865608124216918714078556870196258720370166470087229420406848049475146273951286950904731604,56245038603079082110803134756218856797307037154313600128620501,24016036961624486269438030772443094,309095714281007814782337029627237601471823255073659752370460395653439121512430780824651440034555569396362781002930173,309095864752865012659382713173960629325244621264734889599285142743304245965611032162472853810342596995870416729282559]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 197234890848591277969198536828075466461069010909149616213599151946175407488913134199892056817411499850810113589015455581012825403060782700623131699068452942874480767832868530025428696367499111471631508123188970745227844280513934969428360082918008055722082391552089772352504723282218530819726999991339442612774224572075502596199902280348853698396551535971109119641505190644156635533398692160496720002232396301225465233119773851467577633504573531262884227555445022445280559707699993271020975691896437378278703741059703268100667505075371224390902590461657082097646508260021925342254002305946775636120717076928904166389837839620587004362863975407284753302870273087750075892628548885348112238729667723367271107171378730744529260282440040557222365955965554203860530792228010081566973274426867562176167841425501787665405590642674698704705260448539681749078748050655734183837983256892973655011665851639451728563402708835431891496256488919180410953132196524151144418047108419684214297949276739006506560194720101050641047859299486184222970985899064245671523173552580881773976261296879737292080411998415724696146011763979712695234891759874231314322672822827207219514650740676054847415797148207376109100673228915381297642382879503114256505609595180089496069992909883644107506785841949428850402889360364020994696315059398743299291689619324858249570872131840013658605130107832385736001960399529899221420536352195988817988405140553954829241973636689997264287916464209349220242929116782652236172480486245193276816816136320173539110821083978362092292377538094167378859866681137126227043382814011429542394626694058403293626065088425991822324904486313172121762526321685916618825472144488259379123232041415597455969259154037026081874644101317268154800766105548154113446895328214575702787358743645204470725974879386693991875115032646713474165102222670268454625497641431047818698006647574555218661823340563783644649821282121033533042267948519221171578367558687270711512819616468427571681367261183429513980483336812741035777344024838048677594893212792683597323635843823848689616537832625354681414918224890625978980682480450554557509566335586569121403401057780307002672017770695111496339461991320682555542415654385919331934187609816362110925051743974698129500574767286943866224526703199114240886671764078716534250066191505186009555767456904270620869014982399773894682622462398493268571213509869771723738990491929077654275654643247368736389838045535185785496330268886025200432146925892798862319894686870839621484717651383497093860752482933453076148272518370250400289206498771672846265757805543192510628270644702109421203575562125847982652877812504212201552992556265067625664757805484264828302888170170374397579170756844622946258009452613626238308035178233597335895210534534763987446018209209891397995359313545138880191529052566857425716895057795324254260139896217815245721601065799794239340527592562993335798251966515457429598741280800795077117652638912190362609815454078993283870218487205986948012052590698180180338574955029606839144555695455991607762982650602183559552223557267417916773250902536845641022330519800699739017057404891360454639662188437330585255589890499798638355568123760795314164260916889294029710437124324)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1432996816622544186478021291450325686210143044328794365044806192124404258655143424928709760901217294300595534943829889260933682042601819104352262,34239015205649089571513020943800356,2836676897382754238310390110406990239963249,43484089617517743236688503462456181189098715846773,40891873363221060687834253123819734,37731410419007740564313613191359420874108963147711712771978983192603777655518271956625356910484594850739499047127,309095714189263385184722495874501227944594187308118946401999578848611671114182812840034682489359685422022214356670877,2858440342732628243109852648782449954888094,30505982130228837129034101865355679,170160738040838447601477592896631085472,41378641290187648300924877615634849,30506011848043777960028196129511842,41378651200961074725771479485225379,1311156243273427170388779330397614541892891046219291046,30505982130226771129770626296584615,38944613459446990969652016743193001,757350522984639668594900515733198843897171211513764275,165508845277881161367997191047443880429,3387302566035782247365610772974,124843250517356637914006398099448192833272368782560366871767093896985961565332278432242159,1355845137446413030984783555803250922232304,329669314529125799651982405620890868210,32453885800301659398955601280637427,20690286321143486287009124411906549,3356909973265289979146504787313556869071859900012061423663804069583359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2547223363371000197243640285886390814850011520895898815256870186869512977078843047881292552558322270798145078205668239289948343744394997472288726365212790979661324621697850375685792276425500897365070062344633792934142602235913775999399725579737811434376722180122314484199960702096334305131747300021752118100369236624032148850775847016631070525457432783133202750076970100702341024923435351933486784360623760764366608085224559553526817983427750908238772053630281781624879073569896665920258245633268397198609027330737504654286952023781928722337789713518353477476620666092216164347270297175727888921974438285357815511389323759264007148062775440111925982530536321872698138570544206210617236749888692213340431222918473582817249185266474163978443381173613878602864157679207799083369982938769272509675571580670122091721234835578573630597344372290094903070017651698294947743371127007076485125168947217618027603657548862935628237487129950882460373885109204713828110627973878466268990575904001376152162833769674450638436488292792163665860272617457005719207204233612600405728704468766939380442970705191521952810450055458261892612260537933782106384766659433097403833425007730025068755180822691610302214377101671182505224237635335922391877224539589928685961678712267923530109952815469332457415981757758418012422776846438490689718667728217338556644629542022149045797657340633451396023184785701224404145052979050573584190375921149714094838279641280090759981241003052236031538862657289924458367403929363052411115385056094550369736222929078166769164997409590137818368333346328870362782107790701317955275912981404417826727867038240527879547637072411325183873933557987335766303471322433906565981549947463270254972818143356418177669719275906422006930852326943172329368481752075504456709063398603109206951881561781501434184902512498222578052541379200995673682505355938810584840433297062797807169026578098415312975193150067492251788835041142222036676513067041988188831319162950975534337037437347821852105149170489249524737684195338188132562792288815947584635702416263020801420703128977053003858566429663108538579512956450965396960564392902917101161372038374795097046522071571207401991937339077216989821706089034197130027384835740193633345609949815752194748226247847292472821021877774627579048535796448974398145275392321406469103900785262847445227162602760348457624656173768111326589859171891367884654813724659465195170378534617947524560698628427889267677907835861647921663533308242437546977840398402394875819997108008118805669722918933513473525955772867325987896836997902968659162832317749344529752271236056090169236616728862271087771006783607510228227030946615481517089295669663130593516409606742879170528901163982989209744125312127787928287104325946635818200748097162224806983306040967437096455298235857458458743555436747896762347700606054637536880461678607419087183953333491207096161336203217044899800)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27747594227541633876099684167784966,38376715904947604845021347116554759,27747594231168411334943571691903498,35375028240459041000980267101985302,348268039597815355338288729511734614551,2177964679743216948405753035524183924677148,38944692687609505252004010407238174,169927248696635096954930968069861566026720979726367896657180796249619455871818449398190894530979774862548240593423618727140137506,38944732301690909904082197569083944,291120890879548459426307418228157782607,353584951580955029456525739244800514677,628638988460979173249864023317772475993859972429667753137308703359,1023761444535974354689738071700044242614395191079213827,348931598722219786935161185063677270968,329669314667782341887047811617607130041,37731557238762462809598985155857004056366516419646789119962853605202585929106493108566333352090329953327764315074,40242836246231619887547615263857604,348265037206904216298512341443082001350,319035409274728763442752692241749253063,3367493107260429024131475971016,39593719915587217542358865932458955,37731410423494065574335464795495481299801694399409433959720877511559998050010377407879729757379950076276844370915,3723877189607836876930057804772,37731410423494065574335464795495481299801694399409433959720895471588645213557187034628265442531815543624989514727,8378056119753694380935836195015104244502990653292512844699797828979032532741617692637743022611455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3143007410286288713278333243271400096681433292594081255725258859727573389857678152334727363872600400277022268301864075781882709553549340232912332907559582985524055797979320183275922608119935886519866974509431664887498304020106829552560819995560706014858545023114151215541494979280857354440184983462812126013788168719722220603161080729092373584162123931854010495332747775063192908426161508223254320796724859781810854717300831176571586689524790509145660351099215444692102004645870318061585796548721821755289016690406419694868643389873287571488561816758191782979191114035246368764487918684240374603746770324208769113392588702158372269323561611749422788539704033414950700042909118535790025249065716139835552437219124372066015864532765695298344841692707305507977781255907107666364468139223387305620322208443720277536657112232096043940727062893068716811758892907566703350860509860326253256010777803992826851322481441581945836769484009551420174196577517417660056001787755331963249900547625089994279510591560235430323921719481202984698716653654314726274540643138287214637310943845615692710510553303766191325002348850782295192304653348683468850815159381678395930304053536531584668365494873680013664775214060372938669774171819970824671245944612919527324341498717425585623051399172962934173708869575437031252883949417150810934886839266513396911425850231174108123923641497195984208880470751155852660749417919894238311392490781774710850699892616599124611593474911307558248602482869343382315381744847100059722463127438056391640515462154073718804946666007025277131589237276004813401873656907231821344796549097093777734322839890085729042900938259216732316377175849149621020441040420289054660912655276051416841202213884778205939231913069390792085545110490905979929992526063921936604093121776792077073059218684572068942003713764981022981379649871421130428013865790724304602090573558799534440278218728336705556069690068535245909459121996205415987465701756397452091872475600891354699956445237795891629478665250177235724273314569448175142746058893952664900343575418869559762632549384519351723880770562543079958361833374515127618740574980049045083236019514972317167662567080250869490667479146212705601291880081925253964836529296075901029751267596752579246629850413663349378253791490330374423863237148044706551244750328119473256034504158035105865864652183486255711228521241126626319589658661247125217044785507361258979970059200044773775591057444687443894554694303301000419853486457556830448815233228596616549123495658803310924151622693961078635578272008800667139362579749175869428075225392747965602656662064228990798026159683423095651025984623224730059963111492813391808280152325332686967373241880391259527330968895207962336282890951729026816033463003548917823036423482981415369958219235576436419949172116082717457690722180756803405133823051685970985718098488620799490904961463944672565026357801380697412895708363030557296422775158342422472)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [319035490681676628362598036925857143811,319035247173919140771102373584718273541,4605885061461677926554622167418881994604699023365409418911239930610340431440488522401762334255269833745734684,356243407532905944832218536410596056094,249910522485671580254054933223639653407,33103031893494947555978831926139936,169927165923411124798351114173098973758614138680830424680433467709434965710468859454265708908762760106760819309842459559044062246,168832401401367738744595938026693499946,1229689317044182491977054143453099953479446687733039914145117154524307225272712043336022975500665418685484,329669314529127012709926735964586646573,289792231365707957145473342084058586158,674797839240816683908515875846543339218722305570103554152979320861490272301342161038040164896212279243092656891894832,203097549935477748943210862615249878370926339212352793318651355674113436566034165141329224909058218042167038786640888257151343676,16226908237829729717828490520271935,16226957768730665740421124818312258,339710811823014592576068677,170161792894512194073850083333445196870,1383067729964322290150238304213987380173896,203097136674610879744804939463280653825084117371264739348957181660733276128988181970892886898060962679764827625034789347337018441,22123727749190213382068843521576820494615125069,5909976340443917542420293184788708812340355308349266074710,22658951078472250966927298760814463759206849624,41378651200962255659687762567568473,5909976340443917504303351177660461240950784047741783252064,199129957238692059277636178043274022466557583609330748035258489955,41522631667882115703284710234559152807448981651864146373437158039851474024,396611798474068551750986219417274030341372973915222672745144523886,48414526210852510768006950322363239986562634938611831073938544,2532112090638445687272443737558024222675357682431584544470943208382950858262890739251494844879667715304945345786150394996,249915309540382373162649961903466257525,789917719512235413221253113381120391029733507305633873968788970615,1436853423636523941565660211333984576695539652645231736,41468604950067456089209,96427856828202430009819342711668004930180967361344805863955581,5709589710994560870799236688023364626264038527,2613538739745424584005638087542856827477142,24792130941725712476715521776795176359476831481906301113311334189986730091119416233138002635100971053680204219850214554573975,2700703529128402341945454191438290191129754,181237399315404638158211202750792429971251141123229,1312283013928137232566794991227374256004255,91719977817954298160387153946066340369478393011362,2700680932252473998375614826718265425271972,2700667639972516149216885788647662621826219,111655694250566956458712576699082522008843514830712938643107718465092497791626791095236997120871405623227766498755575526569975485034397801648,2700641054682166295609862784042866656255222,249905005630645305594903428385948310780,751327671079381300143742187551607743700505094623698173,831335448991040951550665569918770315875511346165804927940864829759837964610201438866718753300390632283294430784094579734403232887429610195072825073028144393,442665837342659405557307462948693549225723297525637636143500959050,12776008300748285719172212175508065496342262917172655365451,16861486094471653203070492751415909403920318064072526948988553758312434248680768670844824371551473021760991113866844711059056374057167549154809253826589921593509948024657067388969106382188,462411892030513878063167093139381755285516127913240594503684267394,93418447403906100664699640552892477067971247552284509005931449822940782029038649912633185545164274790454060305368680418017349656161858723244,18551893760733613016036443380869122263535204936350108778144669659982899369689564312712636338819727183731842428980188955121536284446147205328814514075682571251551382524968148470,3089840292554766771837049716848330816752470536654248058363,1547501512941655631819786535140562089823844020479401470,1589865687687089797729800373981406329675263]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 205525296168065757680748454187364934500283009660384256130781262215826560040595616226780062140935894034704945515896659588950755798478328386058928462327622239191754319734109556672992131121427221982564784695902342788139392593367616729608928394681055782395677759310476150000970021399341286433704090089197197378143685001258167879336384007499891975561964534324648237845383288596569541698166424810988599023368107201729240181862953739699250889911157067435380355041144038974607333179042768036428593444330450857490089505057064393015758307561042252971539589087253902172051467920961544153320350235097264333322343594754816843197314724115413081442033400168595681716064963449623799534846588778167773289214940183196107934870804236461779313121473601935381310956216944345467832854088721147228091509271687096603258630771258506520491188882539343315318540815829205533334208063417129346694249690879528572440523160667578805245609775161994430510949193923793535614666011409381900517191668157333272278966285641733478066428954821250916964911796662222646141790550151967965945667866451265875123541328104106190509365172170756701925824466987509660229425612050258180447892711965973078104189698661495588215621991385820027212620407332963097409303191422714614892423777612181784213064210809432383844967976961119049416125212250574033361720396012136510149705890560588894876331096377884433339086320755009927674919818858584966223019986931386417581917977044606970565854746986844480060057619704089293261812730356912481145702008856043428433812424279786489400371126265975071798170128061878583138554402187660801707157087662830024964040868207611552689622297694489386838154895697366504808633981518089878426915976198811477244720655698366205778026224434702968461159097814293151365303287471173385177638574540267451866263813027505872280087773833500573703724072241033895790648109027742477211690995035461071716457658897231126541579131481511756119990991635114682817102670218257935753916850135213912200836803904152593098256017010300020601098774974476018563698547933792077209681463122097234626890710509226931889306181667367916375236562223408848535405489638125257401268240412087638423025632708141322875571632857613918376696382466294845222480188597195446881410973463766959968730192185694460652365037759002482435253983805578016791246739542361661202664429974046147881941291366298765062858930687744484466676852215911946051896908475773508052691163106635139251384520676705683049522241549995210729624354193603857446595161217934183743882180352104862068865127659263155218547751812733172637727599440583163565892210070084765858519796645519946161162371816507696102796185937000502829906393856982959989841157373212804361405376122929268874349127666668041958735345035679406696079057215530530694579947641136875847667473504595023486760517712162043185569827172429954760868438990952787814681165001781572143239758357977769629146256364956487093539032188603579473016859466642161386449858527520944499325332201038484783251887459135584781751854113259625523702704639885)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [199398154735197429860928601628237471266,3390072630955271054166836839292845527065009796,11770763109538004475428670007440092314862506571931815780022,2814902813908429049165974065099229397884607,30992779767755925229732102632578994,169927165923411122393553597344894073226844279910955281604276842377550168801533163628179286299041744242880778249000100518835625983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5152285897468713692109846645299650752080406823521277807763745154381827899365805419284476460262981648575530882073469547713034742257178045064954744113407039529087766151479069381601020325632636974299832407288198544524997260307855687329494756281658357342668540145685889164380206867328033849364019795372141882221863405473867361757778847553706328544601430736822277650532456595726340439071797635682353977567999922742486794623099730321624564552855096057674926385165414957395293997878035334992017988687991814281635975801756706802274694937199286408299107895760064692551681435225698255906092627685212618938923413293561137144424991416099640116376413155092641534021805254132626819727966308798649092626990202042614925269009510403440529606243322278940723523568798849238797873093504462959646473210002397624152001490399811657382461596229752986107177927459239029627979754933270509429065259614822514961847203208343543797366104425829581061111255680824148676667352599479951367289787322140867957857571456206611181663772785873281907474138513366061591973435504769996847204103229694949562095362976798911746131527934493574786949043030059973700408573523520250236967833312713457674251854051913967489663814376279593364962403710133118531189962119000541985595158765648526225941350775368721159106986014094282329042529958837777554420292890007259261357093863999142816050240443560487756832332155391483849464164846451412771639051448853911817912484058641041163212042907470490411402335009163940357802030684090285860392749882450482166026055872360782608996045786999614608233706916779036059971632597157686811181500345888407835651805005816966926054897491881873782171683627636694580440078872145384651676732155188027018222861545571645937728539820211632657605946222986649811864666858239585020387806485648915433928955416690244387735384163720181383513045775521523797403654931532160624367876468812128797274282254972469353726571430141296481011658639837167841676761236412556718847728954957334934508181330913137255485085590213864231983968813856439850545937064180694033925368081762227015497767214062733408579592725607418552741368256104066757615853237796264852183657852194958467104440946062963124836696550592099502911487470591332750118432516680213985026691713702681238550121803858451463392811674858026075413171829182824365682374479379613312242298771527623817708823834020193077392469112151683794058923903459576357875521770912992175117670225955237874076760293913791285416622087624535298438330835150995058382230131873923654260860532156283540020805537109815002300482281642988190061655028997631942958965290372960019161931521154949797238642634551471275267052220240067970441902852934839227036143729760423917335220685006110023994837151480019429974018410872367112251497850734875451874791219332396670751233778453740668074742108251577384966427444193120472090667008538292927797970473529489348530882800310026465)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [751328401830199965595201289394025873053751355124293635,149555026402185488368925382456721809412,37043332186932875993094,751327671079381300143742187551609514912241527158022151,11770763109538093678408134901956680582491259438317898833929,96426042353473640226272527959391495109624083894238692582105098,2532112090638445651435160597337694067162935136419529383919891654762824852702213549165216184134176585059483747257164079115,26612502229795121375705987180404766,2783027041501647588781717528651,291386395728490602639401060,1484780446785067220994414828219895286420228250608345205,21806581506356510320772205302973726674199408110132513702856618188912636345315386612421777191568488042557922498152273466521632888452554884,2384862340519209554390060046484558734631045,4697647407376391284537594416685705429650545336720032837701552720095214439181010319155702029153963106441371813,309095714152562930300087444406775563197421425574350598319933961052641111985923146272037095478501090194651165684670630,1484780446785067220994414828219895286420228250608345260,10691527065739560713736830085046195052333211502576534823101,2532112090638445651435160597337694067162935136421848559443307554387303719735214236670688791441880022201248734409216073918,319035247015450725451359883978148421823,1383067730451070395567316394246195442622657,92450728745524731138657881690561179820553283182806,414716567773245223238076170766956354420101698423471648527903629541,291121621571191648023484418125582278956,50624580874352165439036686918879951579971209912634305472110899,889040219637306297616824864785008500171589882520641874,93547390294870793949479441731888302419371734606165,291121621264182518133100163774046478704,41216362200273177273371357299253702,6269205881919887594917041128543063092142336551098932027631021882823443939803965645048409554551772582998403391772190332451050593652428055735099826687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31463494876635210310705652159051588605488673989932397620050664656031561086975201512459704056735076332708418362378511240918618667093614953552575454726334335019563501270259619456975909600620017976891392356244393591527178286249152692706520096819337071683551284654681051841749901943827654849512559598753228559401355080805474750591200225366454494565624864792412053926011796994727365303460451807163584739907300793233941704183819557463054410302052716172268729841087395838780931216095321309868742792908121129077798660225802042644250169710374187565304496471651866119958277631045549898595170843694162533125580476874957431620955734269608916826032663613930586250055817050927705983296151662840880841780529934493616186221595619427359079068119816621666690777770544038635460574493982342555845922723950057629260706993400811679169302488392981952413251398508468269059941520048729930811645256172393623930881339116110950324927711569728331087740588675081002416135932094167637390771284351719401223659908355265853930808527883843712858469052865159602919232551901231326971388467412839994051272989074797197660417519206148333682334006076714451159265073705715050751389678435215414125587862975941699165146533283388113733068704980665298046006383187754969889196456484981223370637793381957582734230299309140487069695837216791836239638623346749609618756079571023975872179883316245316975864833225448935922254133865821802146893558977752753315703168521527754673183398318335116091151191793043281308993547015903284905108988530291369668629143378766633175437019125065199960814813137630804612350979149297869741067384983775697784441548339662874411014672004334339176913261346680164191624287456355357437548017443028492108175788543955934273812827931211224809056610018905163257654537232125795364206071900516038854294434139612796353596288134563708182516569937942064672709450832688036330247041535533654948253060738431626403008006209462507987945440741008303310649396923051279138873377396677077230239797323511132643428007884203458937647852382070319729161886300891735213729350837722605025608852574795476521039378734849607642161015095923723664775782522680271029462766410358288309861762663370815094149476505771381834592950907880352893361684817913397648391367567244366677514725351518663523812325697951224884757584586119843804941800931639029563176306235534057188155446685245229418696963804247040501089170848354940257916054004095929744502417539256338007780195973311814988438180789024328537918789127155544968453490533479722984752421453069828661489091358725172284784668254335590055602926008044072193910692872716653444247509776546361045125202874622875505141210919215642282013301594298665901276335522580094591288398335463056153097215045304695610137789238508463714288651526030218228051099632411373083437036803053630891878429443591459986878364998700270583005606351261782147341233651517667624663320623794304966094779164491262572141167443444162909120952848884228660310339698)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [285804709538551309249968111220112794140,541404747607975161201562491379022442872830799835996540228992082466,8438462911337139104350621743030823,17127529484558481942483090214430556212955548869535961066069295771523256407050631467682871878633121214456239974570769759397895410588689063,231292872898341498419944599313238295004061693898085098110145043574010226975495388121536204911464128059635325453052618070169489513011652464430953336237222689398778340013,1125551379822125434284487087934890239882742218122535637,186101412449195287723477958141342393084,1125528726546746805287956826877861164991698510301897473,16771211261670812559405120982744751110013756163,139936580110663733344860221246976458174942791962566692672063303358151298713408830515066422759130206347697477392388693389596498107470868226856,305742967216069981009046641445880341297,1484780446785067220994414828219895286420228250608345907,24016036961629357074582212615381812,2532112090638445651435160597337694067162935136421848478550303114521600319521846327882672314472922132570753483927840105276,41378641286560870842080990091748157,309095714189263385184956127604698982807975480520245185478919379197668911100490019124839940361557619897584780644033348,2613619156984484253889960876215674388292446,38944752108731390896214008426144610,7356780824640326288834309685353599735211386168086915818339,3390088985777017979516625629686627580801819540,26855039444711831132089280185312149,1664380729287180924147423014080525950733953071106302870,2613536078936475397094898540425503969059805,309095714189263385184956127604698982807975480520042976004281418360913209380067954092734889648215161175920185704555486,4697656369089957528863976234557393123858217122966777010861075591848630396628201994341231280175420200534418399,30508002606742675961034522754327537,6294210361358173137243976411885159876770538886929854825869302983663560612851741684249312345103273341973250815998569972976963541762832980640356475903]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17714771898399950952383873476420551004748255835658918393429592236683835110466076443745726803237131601672490955314446823862107895503070602082109910532272495696789923834860798076551131859270281216632631445704557017312545160500637994967928809436553331552269723360823984501823556297898105841609606782485970443413341998604363558245902530939431312434139286177595074934235124516327521557439352741655715038162447516984233208907445247636884277656579635191216413424546863124393225902349584714124651538870066267009218586908940235852074580235034396836322429098382849156090824401639594553067857679212332712100890095211070761981978555378623272343204924258608036693408703775248013787499901916260454653188285703300638975175551844034952274221775103168255683959144006170400582760815926383897317645639917205618938321928603332876940931847244630605554132537805117934378425700383495302802852350332690161866193991532647217755486591659528427381153158337005551350534154848513591989167521726023259755682153821793161938065868040759770644235148795106521823525310702676976991560082145012451724659419571724989112184896857122000993254434950366974923832755078088570945079015898737516287810440154947458743960837027630135637525047142528229423343871214959315412841346760153302963413507606990869120745736868691116854499472454571558115856873851746875671951809671583642072909875408654688493019579581803707073967568515107896325405253644809193959848141661763935917206859560651101684444976925055207220097587252103077838382119588897794814468956825177986055349981974581980535339187586752163608093192406281531285713795879590118010090972628689289490714274914728454185690481394569016874800224172582017039896777093718499536529217265529141518560384016989710773287805118310475658531555427284377737031941480161834329964734310072991030358751355458939223979579690833370065841639410761514455551469349191874437359800056881491792204922888873197594508630103110713334108526800639993624425069773731501026836034273654567136486682078782676948392588604323822815957702920944255943058159052077064454487478675817595405863445867671487985096060993172503178576177222039964854579013238863271284894104094768241648219316788437313945726092584617803336731844720791328149183252904178890962009667053925375671340400855345505973800800217239879950713412262952221023500320334403916729772708049366566905236083654110312684647071024432646841349500524153179416230077243886671548562123055673693768768998320479953389435476848331471676807299354427129003177315930021585127656641707253030895719102969018530215625363544764519554248118336811039921079515480598258719866745406551908058569993000026128944461285753617327842863341908221705441809458602770596876160099695402530311895361074983710588598179099768792826455379858800778676234948778064621377018383655308266904553487877371825493553243113913125598064696229216455140083632624)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [291120890879548459426253355237125072049,6204263382084265172788829665875665771717208511747213010138,6228792296050676321308072008263632526212047700749484565812,181602774724732711589776882802620696385841525695809,37731410423494065574335464795495481299801694399419308594272634077259913254402826427335801959010639763392189015393,11285489353472046257530441827488306965240620387,111694650966096203702588197152141438696898802048342889495340389,175756991248212582394792564435435653304616616633706,126334613105506422842386766626179992062433803538559134304950739500804702527267462589982070,150928811606085998838742377996630957123775578509201360174444959078358496094509628656222212607024047480,82974010020603070232408449419669643074020256581773795867705103578545292415289948961140896326550404342213971027321,7358117003383182660151659091892805435215372896890992503670994481316362622476978509698066222315371616136603005,2572472060214949313490269095842309774071863618294886928763212378363386377244979734144675332753648222876544689104975570302,1312283015550938009848067245114679184008576,329669233399483758415199645743065769345,345250942832142866796947810366263738579951416123297442607932180272242492832953979288859550217805846385362275907569305342842512773,1128512018905386337617173691736183018745653486136272290,167500983667997696181555349524105078179,30114925302646049254640923901194218726403172774595447911114755832424338285859490407866,4040908328268771496990140016059,173312764309676010974038392263805720429243895981662601814878610677251897305840003702392613292256209495956917383261339942566077885,178639515716708550299290473010750778148262304207096888052252409597848808078092167077604212868730511421862906355498584826126190709156432324032,266529767695598123919132492766916388292,5060991475183430023127602636230,2552298233042487080078221830171500676639474875266040482668790186428550242596948742138723820961547648493429528168298456522,329669233399487385192874699813278983627,51026192902522780682207318779638066150645837981491759970788813,137392394573668935678967368022059078845729757504982,10740566927067379903538727990316546815644294883209476580826,3383869918526100078070268765722008767985144343756986691604154487711198,38032207385334822157496079032413473636427823598431654610948492374723454159615432756578952332681063935180183971298,757360024351110214282052478696268658165903509010720229,618758128078954388422463714700389419946213746619959810849466787304,19536841309480566674662699991572169336125335017,11285489348818125461619362009094452537007449578,55636695267561569363436,24502210573399579331113700734215663,50825325566163519588541981122856771445343358814840731755619831,50825325566163519410119685980999581266811370652497114833626616,904042537914438146442014040616412695265985406905558525,1463414912569511308230160771712059937508374436721658698054834506752350538404612658122033339450829745941651174793556241484385327299467639542785535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 153011347522058781356248743731445065645693482510188113558203244264285008258388063902868184602991079083244670564874663896135025332782311924173844305006177213475971931514948386333528718198085500859870089058350430964127524376685552652202889521258827049759501647010907506977836589202364898758810676389115750701359508405201941913408770348211894908041704173463807050334184742622603229709111955851152219492745344639634516112926980596694579010923573451426742142543233277260873361442771397420528643380579594881321643186804594649204794463865652173197095875091092419235123049042457602802849662734667250235169485904348910180171999836280048588206338480799122074331082467917970368470319023114501358248948413655673314148366252279844917770793091385615695980602767199001456607986729319408390272852217781364693195356326850703644038908979864774666277982806749786389490203764863331566132616564398166998823323897657869888040642227660217037721243691199104522481739814508815508311689993328976140213745303796522612775513103698942931781303305690052033589766738659200022536390422816389525125221464036018146543980482921449427978730136223429074390191981273459005592263042574277110701368480236543832084605442615155325979882496762538395436792073447179275104527120372641279001117882443662810500134449686808293945242314671857802874890378315418017186114612703379018180833107648632056210373703378244251757170082073437099300241679957184745981375197730994377483890846191514563623338805838234499404073128310181660433964744760999057102323362247347030644851250548481884188062107102652644872965839546381258362862350116107359188997486241667182160728820843838587270507655286361969145785320541111349582862099822932957072028380692997233633158250528417192773935487955773111808433684429750908253270561814726900673533589317989101298003489186771693804030496116741746374516212442313397849774557364052308662136402806895489603074169193527697605625879949868387212647406157321904962909661240759816056538844969347002438550776246232023870815192909608210929028936689851196559781869633506392997834836759037810220998180282698677401756117808629118645862117390452153594789987984668123915457361367821801458045617312131038907515530077482173160225838418356552026674135130570250414113044860583467292900385378625882945144731740038072425211614492137728416660655377291764019339886762456000060042780564971226495094217777356289877667277307463568030499566400980630446803687710374174927400443627842368156721002074651602389029992665355433380051694868882556060108107686317234448109344513154846232511418878260966641664228548004471890561766748977334172904764681278217352317184731320112785333731509619968342395519750560573859979182162712235780599886671845177833684915161213403149023448649810154153814144469115731957424677555261729126145540264419741945473387758204469843702295129362308239317474644072664971305089831852121751409542616698543359943338471823221396071395752382194806964126920126247681278995051346768070426)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37731410423494065574335464795495481299801694399409433959941595781560805984985024374563671785606211707074326406772,309095714189263385184956127604698982807975480520245198642955837767317248340243479583643980223444544966223687432906590,618758128078954388422463714700389419916472960908306840036079609696,1311151126501245842051553263039449230376418546762327916,31072162645232322596391454638137576566002183034457638381861452840468449580766625275760218781118175780033806478576837627848624,31072162645232322596391454638137576566002183034457638381861457777384076773719500072892189731958560043469569872316319114831802,33145112095429237358846003863637762765387444234446840798940231627743362974178149457700253890653360592905429273944124969096299828281475585962487213512102276957271251758476699603,269494051677215382143704076921754663559983063900946385458225248239276950212182335385312356648694985753257300154001674197066525983889196298921577655931207876993639476974324835428344,469958340557783614855445121511166465584173143557714354737737792055607618490623378608134542155300777453255727829708429546546690540885042884914212019410468021973943855103]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 515650046010890033631909587834705431275452545970556124205641089767271720163066996904409758114988650644997254933926163586313830935086163040109306143818052111595487922541437025160935619681201529177157404089155886405137379133188676932426288665711103719516080379491487075468387909468771913435330077501006136633509912916959821264694194169236733761923018428039284978728343773733097355055000838577166053472584381538292061112571087509253781060922737003154424742644537449448076084210537390529425444406191313303855151671156810384639134799866806421538986309282315982282780958810842588127237692248862699211603004490632269839503248477536975000555157703087400919572421013281812950676980457954571952988639132232171736261457309336372253584837687813990874919848741085881590644211641138143999239520880801151404208861822393418340606404176700173620674716813561426644700446113792273649162367316186683019199020104380967043612293575854547402712575638082786072866602887340120240162593757609692539814311163211453066311095839198474637654394580531734303882306933515624896024342698510498345840947806836867487606345543416324448615476033133398431476971631470606578453588605132563506144021975497154127411191844605806318813914843355800585526695787477770175751900616019538075104278908891824598091229281323513043628385611744630841263502922011659797151942928195452215410229190352434902104581400788435176923259561183956253064831246028557769740551745498760750413001632143547980407021647033183813676966243386477976619676242117778962591589846971031120207073854755519953571211717634332333337155688889391401074150305407054549492298236236752446979973180869745211489230506376677824040324452011131064880124505903205270961687866732474389982055719350196784729500576983016706636340843304252824602269631653624839891937548324192718655948562517521691806785831915377127081126506709614337684541843865804908248756676180963484986511373039012682861649968744142874078800891601731420602402259302593508382619176779541172847731498756824211635269939587011890996205431463350209722125981357148222201992015058456818543175271765812753151380135766574645616467190733142241935728350222416632653487285932024152027786605200928612038923745090508326211585825380037806318705299069348464198351874360801196351709798058037895512443314874762102203538881771107880781682354459271521047005396103728543894916902158652576635510873389540874782884116113022866571293169397165544731915875522734495848295946440598338183483752347028237504893668509414562730024067324338286060331654888139346297581570650125024669058975918194366751891061245867172780231989703694511163079398883397716003182273502485423495199455592059723911743331487359406668593472834780070943515160888691544363829970709236529097702853557710506665787249745297941007118928664223190660529191517706287205488360)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [184603954293826348342988321237832606983370188516110417363202424299140879164460236145054710310118045798106675705199494267414822756976981190684,598692458358539908584387942368799353050900589327853712,751327671079381300143742187551607743700505094623701137,4605885061461677926554622167418881994604699023365409418938183078803809324338992233223104466016354674768193757,4763885865754938757151812823263,43830076421878430410980,1312283014171645010607306083991334534523109,5568642478275355416194690383729118296635280446881772852934468594833707392296760775470316009603652749745692938764009613542,162185369907639984124877254714673342696,3060159659500559135636301460424203072000821881671385185910459260315882,329669233399483758415199645759977302258,20743062252667011225171767838821301548284893149228156002339781012557369197942568023941429194760949580041720990669385878317301,2750658263733822188857743477792074657911229128617488519623086911455762500530623384897088239623376913962649812145288194031641367259385,40891873363220617767747731477670139,163009348602442361325717602422283404291802450766259575609814245435706853434162464642003890450834734507463032687032770133847099201380149635330,2990996126347006224572701944068,2816238216816139561746950496827802397775292710645338406880712727762920543011055879,40891873370475058327414981573388552,1311161359242983128044797339590643471583112456558029067,350936555664548598312626621468933171469,319035490404367178197224513405765822734,27747594223915741879003328620472592,2384868324317345400682418509601883326982419,30830530399282434243916061309020437,30830530399281401352353120112781591,1463414912569511298751692274142818199616851744584983606749630948132706577414661321640980380973977352380652627020660919549691369809630684451973403,164834413870684410684268088925835536671,1350324848062409468033477879998450888616224,95279608895496463020060145423962119009133794666614782075273290655733993608141874929369323045607888972092943932246040388888666729422319528229,26774781336636177137299595848689958,1393965402523501025449061775124585473059113,96426091393336794788851540230116442001113617734973190889285934,2218305682462555122496679866977632396275401574387478702656260339759058108679024906247727893556654601856922931899704264993213627509041,460780045637309454366255693528010100224029257024809381197066119476,1419776810555881488362855416036093819834495982082528246354495581094296305062933245458663770008344928971216051494105141331786675530046,11403619067859631428796342840929257454586333929722229738953403639132336915364484661268333029697414198692699753872777915061333751417121098,1568460177171815787977549467101376294105667460831455563,4234894497747581738902056411654093338353813378446123172834507948310201644868171172675108908938053089518559578226841872403520131352938368034989055137529558989796837893089625,3111276601341732938024427043509810849413616179241627425063635037915767950089876736547389120130108363377029228086297765767705575041379,343779079201188911346063293069800097384679285967448529951256380804039620798820,2384868324154927626423370260761256170039655,373705272998673656417221944676032737719065210172595416621233665779676371937378835705684597465563704585840567380299754841565571435,6848247753448507630765492119472470280082367437836254605234226351647090,4932815997470556532316625430890396940612402859292274506171128682042107896646512905606965305735733865098250138045118949751,343917016829035770394512062413379120242832881437321968487472171202699987149213949081875630231763696584656711699953009333444815230,37731538890773534889026892269289841639670990047126878385184377984040802339553004340556233614051978172540848810367,315254232103636858983678768812980038744516340095754792676620735040547360573742211583038144448103567734735062950226354,267787759967636201095299427116138935015152182516463883859639852984149794204089,23371872504916405923204927478868459401393809850,124973020369624443687148068021263827734839710460349,40891873363220617479537146535258559,40891873363220617479585527731235265,95279608895496463020060145423962119009133794666614781080323268411056727941809705604243427459506608699516593650126392388262592403351957678532,329669314529125799799556358218620348869,103123792443692238705482947723092504981865143941099684446637812124238683241875773856480647583694206561550527145134709510928400884412561327703664471058888,151991143157753269569140726630010158901152432533677789693530903497714075675086,170161711725250024441809645123624774096,10740566924875930405042602154627101413295485019078690875858,209004190202940380823196353708180110006325925910828431311544363477,784067071498770461401611089949412146031064,37731410423494065574335464795495481299801694399430827126271968220481121432994015052901375703716922636955075848670,41378641290187648300942469801421279,3437802979111005735043671369344854618689213527086536526393994362759653,196739374185507006538154966090040584679,12359528740145221108707423069256436806722097656325381564905,12587670685430470575897539691251974971623221586529510341283724703692894300393267165390351900195990627289111929818482092283507084957491805944287865322,1393964077839141371465976512114345084987884,464430075863705340671314505401984931765964694551167998743536670243699016720539360199508047442778296336643570507769819480895174304863901950544780592726989873904940755455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1691673061114659199186315402490428073990923133156142911455131827749546066016329104082116116034044543157800318570876103741279765647241782007438365451990214281770389068958632173371059715150252401084876345792487689575828686460495307467311194328179091298579148021658805089883438486276287435457325483044044546531663188412250048999815548484227577713954822869203645244070586027150800517655048453843945088152841496506780093797855956706980824808356408614840247667953126627129089656111140210623873760627189335165293855838564853506060853725435651348729352655157774301066186539436059663837672299010489587004620066686371060578189416146687720201721780380663018849731247098530974734132212447197533706533942345081904837989202250883246740086310695747995307950719328375326835816048894171463085542577392306529529978007390877501187695045476856794958887947429748034075897705262535988356772759533945720758477503617154308499628926976519835862565307021837575058247199153786930823002257256661285697676031754165393525613236375294386266860536636974886580647801550095801427913471124366939175525850491786299487710105936248817385818103247948542245482182113827703554142981900177065356056613106668229550093107521809045360508072465488044276608252679710852833361002394725494017934796896321017704329527530662424425452995150923044094082514849069927741538763416102097361987569606091508196406634758521557629976798800849879104411003874017756747615041337425875935438849989765973774473759100942929670677192923076228661335266113367215154688625672505995912799388264646384909336934536574341212322432261301917367475018770991676931998373031458628466644217784595753033301321555022007228961245303038689825724506471228734472359084200161829753372078114950329190451640868694550983174340230371575852142379873966991666026361578225104066594204980688434441302591418190189767208501363990172512639326799983577823665770023391777126489727577176275366019757710226585646548970584822519098713349466600714301588335759397174477754663803156479059805063055942827998330961061945192059725952066055085710515929158613731270667935100996348172961804201210654514975745161293867831251747463843569605006686026563138174623338757582648592931401467082359734973610602655258072309084405987823860738321489117206950406100060191344586493663206336415661742888523827136224562001865133266679130502898564690609676523941216893431302228168993521683518031937639292391055617327042507038701773707305059792940325959908139094684466336136489886031348106327654333902250208887018800955998726728732249362592180363102786127407811037553551174289481845036006516983884172351601909059176030154869076307880063995235786109523241521064743619557548645134559097351501795030593569713704785561515205888239541080814793854722226658691380984380720197648193267820976267925898866931949076270342671135927535077554015953489555660363437712012898533183616292670961523079657656738532201120791650584689883738335404661441198372870074731481211811272457312112339344169216478138826471433063655792306282478833015918717803073986475582829746868193976)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277865080990987600887891327645151843055864938248822073951,21454710843069239734609550603848666586326772326,4605885061461677926554622167418881994604699023368020889425519479541846260960428390766584444328370052322667166,51227231776596336242232254154173578973037142684391985727679138,1312283015550848863655619961050123774208676,1536664254124346952222033556149788275090830682283394726419246352890919780094814578185258213822510990933450983606501324975900267476401167127816877,720818581096416789890184998621599252268006212855739677753716517552,1140853046711439197744194433450847648839726446194256695034511007212313608668271456566095489716,12387878778209929081144530290008350565801908677392200373684634345717807203315500102168717844132489689714004318611837758968746106271287944113979665077,904041075297425974236687827035595090907299940160252600,319698887526994758835284775178130172603,1140853046711439197744194433450847648839726446194256678698963228455422248933075637298008271549,40891873363221060687834255539743422,74707140129239177270237477718971132270781157595063648736647567893876853509198686979658918251426286973503209482945,7063966806840012286771105485233333423582390656615651495130644424698569,16021532564313889838003505067460655114091176109340821557488173602680662812407635040110198116166350,464419275394860679286607912526568966582084746930712397158052092414974995359148838915642755316166625037879497618914887032301384233890677432796461471699512001061655685879,315254232103636858983678768812980038744516340095754792676620734974695385129634331886481262253711734371116778688883471,91719977964977550671172290091667736164772108053284,831382299718836245570686395954552610591004089277471275365830818359922105330120796830047198293288686889438322918847008349262209104299693068918079087385357157,95991095520702838247734414007788178035690008370802707883708504275249673407689618704575347,276444759379828170180863779291264593548358375765919910345669395559525221464605017590119532803991070971628568762825125208793845890286180293141825954791967991533448309637,774433390889121496368524646532569827749065528120705256265594263421589323154310202008584226025746774800848497616083081973959787440857926764440463,58309727943280498299119807625067942690324857483013262809587601895997057939,11717663027429545576691523246344172404578352690573989133623421364328195525405432884153,38182514110632894630497951203574881599013700214077013227636633275350586573055745412003828938426702808615389080519,2532112090638445651435160597337694067162935136419529383919891052234630019279849905886897806144549330939344972515253529552,10939826448242171454067678238421301609340202379051207252242468049233691861264137805862825587630051940241366063645723754166975818592426020933338672084,429102029690206727738384300566221835939434808996337207667904760202675992151645642469439793837272046074355727606413505468207856781447277069072545378170153983]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 685394582865805274400139744455336096047021473378036956232713774983496981028057285874878758455999785017924451404726479694307141714893794534517822312065686704591660597859088893498969844108091412736333622620563234201960734109748766894062479808709387229222521822704233946266690222004956737506686060494839979982610269381228440837049416944734300470309019713898989617862786010490943481215719092033556381533619061258757678187036526875317821160415094079316319837058303415920542568804664150105609850437571314792903966916342228335180931984281528724824907421774919491465166982712445026580309710919001622381964207385792857201324382749675627813628244829626374670886448653838369280379591683227632138502245662438765362589025151978930047486675076788732536188909584122245023712076206850490760237847213410818545022053823739112925395953018729578300479012234174209231637511895111561020582194408714836189689614095018774375158971384439302493614254342764002042645233922781681582426606400005509013009234423458023933771809647563947230398773544715882143048566537533010747050688777040753010712548701311806482860770856943986750884079718043956410272737013026114735377814346282364751862329187909791591619113038911546516589362339134243729326735664853877479445068785307359829780148089827216339444140047349852990362169057806908788637481030628206209134102458189430340291416060555816372808810251223386923092284147242568340612445306138777238254899921696955344986038738120235435007394023755981815288063587585806305277136263058501828360997494773426210339966753775133121545496199628777881769109042364707279302530819966652932460071194554518820247343946793958428753099203963919930840509160376670108585740644358930895084028226014639065098923541213705686063288503169442194875296512943906943986532518833690791595428497883755833651802637912542640034797311450947760112237631225549687019858424065203556680882610421396408987579930078853965889781676045841888867112308527808209993762026729022241066110547290032118098198066301913221763671139257310700742452708314111170700802613089345114923371476852285344311444221668859641658841214435386065759998142736896206532613433357389095155947379383857039084459606141649874463730484923400342559691951043406998736843738155120865973624314330862755308258892566199595665720941011644390070994982203442879865373360767632982935947714001738870974706977128636672176580653204888273391632404639335671689137261254396976482565876778808065376050422854222598753124743959326059992933869478194394563364099322907615916393836669092384615681553750552521434442164376831156325548233578189447631184866245208312814593286221050236759030463339473088712412229907607746092854441218877061830749675300641442375653576038976606404063414174864950459013375116985213239312892593803173034855702001116217549643538588680720718252020394225112865324997483102055942324532)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [324955285160786404341989562023324643912987884056739190316118786904926027356872177185865291567962639304825276620573446145567108160,359576863383890665794647245082156150075,373702711406794594203901017207313324395291902247879314045476636406075913814110596527578623062848746792564822877957375704322026815,73348848656312191102284,4605885061461677926554622167418881994604699023365409418911242122996660792670555057938020683902772128254111108,9101175951535870697745079300336381356308424531000732358657778350656828774977196922017422204943058428607180231,2750661649497422017531616336900844978271560216016532337538091657853728556417751376146340522178086050340264562881477987442135388401128,2572472061267224815295350749548502538076237810940565362465447614640942141940745971270906137162039489857546093072147295723,1392048082850757392415728431129718348877092639747698648896707566715733860686256602526379921070657313878846513511733996270215451749887]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 29391272043507943826511063439428975548873301045245114941208607604387664017347914826068941420110653021555042039614814924991371192827015638290250520420567111904859673989325950868480040740760475691155286736828173372226445580527578438321130726204600660473111236431891075703679180395334957656305844579840309773419501599029178784292489903256136271782800422867120348998336842747129429260387651570525034649694761192161244143820152560072826243532124540576750704970340216323411523088612394171220501600861421577147601239313521301476411194411632007088170504200607836624435436167996277085782565399058875244866665977072708687054593218381178563560315010445512031776660683453238139056342760770767481452112002926023416777843517971237803884463983188157425448438940936200555468696087035723736846752917842830305748857506242531147078892767007169310742789756562503514015154571871318476794407811517876181418922376407259635895893382320384581667307212287709841035709896597889104490139762862476894082823208708247205059039932301807068632838768657016705998536248874005761596267586839999619915179665884392252508063181138476016418419616872120554323410269769416617240096863387924635237471230773628248558033794289632088256233865415297423540563882493160312092914839577193254531663890032569197989304755288366419192088353200131103597964395576203938433128981151669182707650379041738451090497328838773123748870964334329884792786922971825975564813953401196836408664177865929022308255849474611237975053474469751709705360681881614318301346738293851561411915197925375362931424351250350620110417661811968953007645378817275061557290694191892886864774865099063431250896713401730823902315091712419938907120103416524079821373027387348879049787096383587478278782917823296762031514108756790331467244890437829502419424888515448609475375874176656870236547569008849056020235023978507624789544625684237430030646882661047207127415373737825634467760621391475912114981622865737903282041380437732644819233447823958844560487912675163443669448550546775334727499770590457896934706558988799143605529398078432771334450283541159310379898818070567649650634145474432018872311628696155057777162816351807049188907155010275617174587587176364402796246146325205546404256650364356356766546260056715479455392672302716581593996616122623436104279959384992917541285381646980279140232075233227320029927598681647489029338154507882145857896712945461526179873360755734155673418042462753194807216418715708113971372262111127098708041985457224133204216005872869569824654709100071601139983037276575304915975914383031082763620307334537085008190233903713750482919024916077302358640413134800031115446336008869716791499198871140408703046589011465971790805432252085628550970047355364861980795523876348725488044140194142543307059209469992093746830)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [178646421488666955292707509421280820491264292346324610651176428253242045142234639698591372356016977976396571198723300698796750740134858075792,2218308390974284656200915321708056162769220488136301018574521874340933697705940435942109702778968861403866013920233589979692464090780,904041076412779016864335375218072187293140528440520361,866958964107665048145801565445603677315305235602711922748873179465385574748989355204788366669127857262738939178466618571572320605851423301802504913071029212232724630106226066651127703742185582253,264594297901469294821334524389027147052115309751527374310366347921416486456042300622778033,309095714244311836926128762664692024805642745857949626402332377022175845486519198704236609694551801750437127447391962,74556741648316064614894305230040930642135696982697943143185090530946433023564512690591041848084489017493419044675,8386797456888047005090453806831823407162593517194652659538,610769278558225060684955619503429588860334972392428500366426184399081845658459458992266595243396269415751460692537174,12588402430474197256442257231608415394521441792972489679113920207860855593308966782649501044031678628174626300626930949669257894782396129492689497952,22533409139296254101576872360779423318930635913404802610909453875522968733196765141428797018737667460531853951679112518574252785964003327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 515726689510135075689513113139198662553050631175491898131126737692525824083901471850632602343562102946572370780347395515845663922717968129599786484940701385417066616820822665990346348697770162132447005422996289840733560650940612086078897702485043954683118224818199626720230091131396279633073284039223623108218931270352155183681969403618622311209241319705397126584759763696434923018007633060541231212007909762907094870531079917592678201135919021997029120385753319225627407351647479137253157508573779008327927007476063611685467650544246953715304250421935369668316593488277817682142331984089909383767131560240122361553708543035165879101567132138281342633925974357304329586474948693683179847191950599303192871198096662150509850976385963204983577623762540566942593292451780550524952494744681998883073218460701721974517070380812462349362349950063498292811587414917302025532648321968481531092716173342468612005386640267764718768626555678345967214714413980586300240162503758478897343718476542293033783262007230871643914883584154712225796214758432517163952427720892025555059006219972466404562376290745455659683805578291039810217889487208018704030026528487635197158240109670105106940745961507669587925504835607879426104862599079707318373669237488405064348886044968033799030370895052260637348726599529370987666342101955081731122117442632178671348436762331753618727856803994060036094511667732698087578483056181910898505323103949834337200022842170840121702398460996669348797585714992161623377616422066515428301642438001089477721091064773474268400773634134819340905709101925599005674570305121877203963936457791585910322546618564777406206278498287550069669766381735950940998368067338621505301664018512138929303536962025454268661082539653898498820585788713438973305275374011240021311727865700739994445825835073584234837072296190917091316420097932984424643101095831592913066574452686964979024041892850195935538306203491754904690864221058369197557524528459359568300285745527600859646065702284298449858776137308559759886079320631223822961943098476475765398844566567475709487473856216054485526935532489189699902055337909353742694906826653385725324711692334074958080927304076119959559776950930090847741370814102103008183167309176701766408241385659634983112132094017427051641672163629921534810341754102403864348495807568465540237084359578272239885399612011735917534134392996325253592934079984362767990826528736422158813229855845861272211286627752329313629309990666439449162744512283338960513308243490182719573847998705732458090459532304246588377918057311616027230463904691875446916130977992140761918905467703863620436508693432778310142189260758561548558007571357022210151217694508452740014217620632899821357403417003243564114303858139627089228546655384458822208069756007129899641402832778418831236182274)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [18172387886232318441670984837690267462957168717509166507093606962592418487308122440663677221614645915228799966837711716124359728489312273,488755031095164003437989609342480767573499732966368322463775961106,696981372642301292319605673295750198767640,329669314608361218967845494937888501787,6920520562268045033207141363674168862919685357041146388592430013482667933824993245891992337956250306190983832966113352462861401507901792599753950568110656860228,72302140759894205680590326950319325077212727401670560296463776326607281895401475211437455757281491925014294311034,5003421929948979697131156802115240832604822126524458585942170323199195119477806609799174633485580051111917823342189588635,5003421929948979697131156434972095191943864093838774275001763503734292139316489944901918994796472192182112688561507643898,94535326041817761977337968455711015369231214086814978210622241905083973938045967871687579461962432757552783461586933155201629856624900846079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5703915915247080015132712699156514145836159753618651701222968770104362325225967334673759655925660914869861803472088956825942016402007029235354454178299872218659696630621490888788596392256230091402946337307005995465514669038773615053895191694560280259281190225559600928992119064974584679706360489910711425934041317080493192194464580202443104789771378709644939326339935468325467822227048549628953937787990205525164304217242138970075442630829639315823608844116636368776959418667619740103609850911263797500896941908989119214605747111493446959058172318705206228688418709821823384829964221385276840542993568768673934069319491799520674978627195744723314754344320643537501257006500028311936995037231354992231554796299666294619056695992574040294676465828238814966075112872154593606287825754413251651226125030915630642778797313927994423523079047730964188462831551663285978102154656685449694929013869503169854022210369842970913927772711501805054253009201306166241720859041807216744919507240576328915339969834310455719187883753761098795163809657837282890246376962749732137122880117060993870447044680954451021789288062386978318763605081550018261465578659855292199572919461932829529615435015305193491095259897635862742035978758700554199152395165502645266091166109696942371618950930084922948935271346019076113954344339692448678927003156356268927829076727510553250348902349975236572053953145882006115158154665676272499946460754002186931821128690042702912148655943327334839594546458931615535028948793406969154589188451665066161580309312964707655966749551189389570533188831363085218665023754411130859123922875008785316789320107712251747261847112785262810137702762313067919062789173851078717503580835912252587423968455494985192698494045677460952251187231601742431610803275261986643015015291381277791134753035833167777960783777501468692781046111900680598521476307003490037015836429918701671332827466103896715171535317253224289142183694239276728556694025580588895821971286589966008897325025565863323290321425919279014710672477700354010990531848094555075112045204222818750502987815898750104320511639863765080698720332432882081889944305987486101126672125415518757861322655419216187726503929991963725699128140676118064195834032531324961243319441582333449012337044269592143291213781396663776530724549733415254411537653110257589511391523999926793156200029600449462220980096233164369892554959633154772047150927032588619241810850976924817599445408680139773276193246443632113526926223769274472663222509390133029172680385095761263652942382332633037525397525838298573536065415974031148354930932893782959162481208289440155656041403041342096080388860712321078920732850160869886975681053756001392203553783514490131818388394524819531722619086795782013543082369820595325212873632377)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [23729359548308867184017236658031531965262410330,610769278558225060684955619503429588860334972392428500366426184399081845658459458992266595243396269181559882022761366,178646421488666955292707526661011567183758862474177076160353122809909755430433988684151892710443511179189694007880476923671112575334813807572,72302140771092929391511948039851399795796422307155640544635814914897842424417534600379023455965420518830187754488,13630809339457348391521168549590009,5003421929948979724008640821303264038653202955702496758836520698476148941865394901025191351638476113344746116407950947322,2091607114002344604003119300752764428199349844995187742284623471348910472443874652850483728317049085341413109595251392395931140376491004867240927633847257264202020249731266689257452543]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7152731619084971511547019285209716988841415074068646561535013367168396312081004770681321752212995332853026312949955355052237840915578866898311530412565859846037020433451033081148357725694091413099178538852929577509616479459466022598691070220228767943566701324424214346131981651419372355703273593063306208868291115327674723039876738650175755754911493909466628836149463167085290411405770370134242694377887734325194308606123777569112948653282892426992189267465514769638071478377244357379418324407631459513013560825476924854532428004260332911770299738669601604630100103406073904343782104314241888600411478113197547285603770729230419703887243669298534228225640837179907915535655433531584585323462163682351231216721832318785345082557076035134421756961308640023375203302891219207049441547174534809614957418474257326365754337418691685027879932694242916470313616197842730308100084794305216195598872950529244816703739984443491610743938858021586067190314184248312884392903768144154946505236166987398369552751567229346141922157988512973291342748844111409584463799265986764472144406960716115127709096348656951022291479445588569290612251081498229751254835422303077678558823993888083759178943658404299395933330735549386730641371455000593289037385551809770829605091103095112443565656050182987217286187663271559402758630691817741964769492783315224577712945656852454695630052044497210722927381106726248426845664773736253270289227552006316724286260133641590159563692275203051984441208441378321056835353158984145405343991976492682843126159436279184684967297814813502927682458832567807906251539541554323927398154060216454785567593674934404766654452950853511468076503217488475358995398174445407027684467852472616755726457012896842779482256117736572213019421605867440734037038375897074995611667594491957084603528159606107752024661768172363779600399480324615264546948653788624823199613186655484314735733051464693293849263753831588718619878725700583514388101847167300378635463775629975162339158269293140402699175850566679189685947454298728011166367970920255316837509786005713601352283073699323805850831467911852688508061075335208488402467444767543225492120270234361203796597347034562510815492639554900576430156929830397159551157351885979051642450273214894559162915309647114105184445386602443728365803623274810039405929042437254768780033440472491723853851263915813201235407250859907514506401317990331395720796942656979596025834117026593736188486336936323793637501690120222739555098157670979160142269661008858484285259033318261029195473865293498656065785426123640489700487957862112116303755420566689113246745902530230748912130996764359321880653918884078241059797547922449607170542999596331219677842768930770086037590917309770090287402027345917828150168186388121327630212989578828463125801299977175588)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [74556796699002082603143996521414744733927608934622619673636008837778545612604914427766918364672396140324717704330,11630833820200960561002662872372953592208747254613692224860183530087208037020687523973540001919004539153180453274707967620671508048262285,59180181741680965498020,70986097948855078532262,44174627834939335126089803117161747356327792084349367481618070274818192565,203531944803308278289485906805230477522285860762815,74556741632637304606968480003157741552599807630505086370184820483537402874166367104080115386437540686297913472454,1659935915683140116701213634757305432311395488910806551350655056959317382689903804069604305830081842855731257269319194259198404028049195178355106896898476926584642143111815265454765567]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2679231255644394465427061398897792578698986267556767872694498997190358640662360388022962376518176573132543587817072291141073961696341719626855437734360606738860233073072629844104384517577955771622950289127508149399141902378131675961836014462386318837929769773031683906942036197709789110919056471820701166250496778934204916955480272653983245806458315115574800123640163152365847274888674301633048889621544830801785104140099352780491608395978242719031071983457744564546643072504787071598929499694794140026730684754751849035327386238807366137496957217748739911308733050002303771231042867360355352949433635490863114032856672506530016762710380947344860037586413887284075526923516486197827344881712620498290258873115151173733369377556740682567928759573430296748363763672535575667891716003620859432361714665037107837897603185095939639086634522619761993578361989679222386508906139506705164798242357310233920844444532205997423709446007359488932198318868651016969214737452114344027488808626821104947714113677812755815690093320211527733252048627126232702445579328478410986482168143667411129144544504582860959434304575603241759168146571050639943360669257022690378539920442674375916350141989270814329272892379848592980621339999054774237662977672455136751107325006851552707511385755396013197187268590548615883184176331829691531971005979956147268590566302322041589837692879230372886877983600415654864998152386690020525448381801464918644569947896531264785445463210261826025321096793524830356636003615331012028326437923796910087684333160464772560461337643397285715237087624577753901804461968250105446564232848820079849567068609564428635602080136507199731370638534608881645424000204295087886220504905528987817753645147266595600550193059169800390126108655915845191092548234545148499873263495035468086288066910807359561820033170432573552040352445836577436652475851603253694429649353203295752636085651020310863869940456566543528937170220337782083694630599696142558972159593743133163901603552373898055162000765690682698856781967873773277402547524516445258454321465502258015440557124445908345235079114992583050052084969801845887296368956943948181249931238582135004745194258730013280653011679898923460929887192395973818346745468454120588149013446841066294537297376176188551337278030089773343600504297976184895012397085312198809096577332420242475950145325910281449965699386036155843216922820944012611058706879519084081649215066936815756244113118851907948508904950307929605641706593068304228185766041152123595681445252713302422836796344369236898252747883328155121001737171652315516653697137336577623562714578945629609032339926719701894766604366855474495277206922490683668631932226184076936194448032880818429300207020554758752494533168978399960846679287782537805790817285072977871866958989917)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [562241828791708731268874776296250243482018923750660329456938468092082572197325259082246378655883894831054]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 463 s19 13824 (Replay.Compact.unpack 463 13824 273222886721842386077133870426875216599835546414204739496064131013426108558624492060342631858458891846105158870547046470124506920807849337555374347567129706258823178363325948966740720580662479072797305525758920440684004470305697420239132884400231810023488133992752395010451702391884455008065690954781718770748853052782463431781399556104150119327426865080482516361131829325248215665948733986071509326301868526801956574701268556394109928487934930060256008361706443664243460659092814306950437239609637005532156146467549111631077042609403282510282251625373989017034763481802860092857756071381258606089712857350221950962202416210893091256923237451959463651745198805555626886424209747743172883559722104479372169425379608104344857739887082820433284956879636693043312287225986127390745652115528311284759802719856336356748414577687790256386664451033802766925014871226752912142116156070939123481544149628257221892075278328150367241459884702532785180346326177911739741216455048485577312635801082549198568927134567242049352716898637314200130876464586748846548034601224806900211903757948453743235441624067370044133378894099174608497988643618521108659177197573819104342162836661947949897933722102291234818006413912844615477869457986921823190560785516917967695958824731666954375510036173303520566080729280631465743640712951078257952712785162421525374976550614587378397469857177211878753940144782907019937317824405493851342021757443485532318574495137470826092957985232987269724306229521263283582186987651823236011778497614515745084472271603992079353081396305042955787991918749086535203954940879657794572528206713656367867305406501331166277877770700766182102702611505812733572989882196027367141918524804666679564981895292397731574542359886692933275206574727670643957007736598628897734273452386719412127300049143053571405676274900218137383719419127916106775642737681547818840907293213179351505566952672605085331251788448329127529919524451110570678548972406533165671458546484345064890013756951362616805525281005447759146373549833225790525711858862234237470517760913051194273076508657479767641092947718202578533168147709351924414465498959063596540137648005559593565033633103346763263392362127259799384097959359379261140622318916450782495112231267782891810872318029628109834694628680756231944634404227759915136338741546885486897649144378041979464333231685885492486133636114521704883662851682208551794629800702005914329425429981049334378622400238861256762415473818438400022262220670651922498538546537135547355514144530092542619481470879536782988)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036752395207588664988973199421728822627611465172206710702835622253494280 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14286
  rw [show get s20 14286 = 3622036752395207588664988973199421728822627611465172206710702835622253494280 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036752395207588664988973199421728822627611465172206710702835622253494280)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = false)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b100 : f 100 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036752395207588664988973199421728822627611465172206710702835622253494280 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036752395207588664988973199421728822627611465172206710702835622253494280 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=168 ∨ z.val=172 ∨ z.val=176 ∨ z.val=181 ∨ z.val=193 ∨ z.val=200 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b36,b38,b39,b42,b48,b49,b56,b61,b65,b77,b84,b86,b88,b90,b96,b100,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j14.mpr trivial)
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
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b100 : total t p u 100 = false := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b36 b38 b39 b42 b48 b49 b56 b61 b65 b77 b84 b86 b88 b90 b96 b100 b102 b112 b113 b120 b125
