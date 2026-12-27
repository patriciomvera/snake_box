import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (leaf 37934560485379))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 44535120011273) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4342031))) (.fork (.fork (leaf 18143082831881) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (leaf 4227349)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4210967) (leaf 84114854322197)) (.fork (leaf 84118612418581) (leaf 84114854322185))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 51129237069845) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 18144022437905) (leaf 53328528793617))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053773) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 61026184060943))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585063) (leaf 96211495673895)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 26941189365801))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4276531) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4325685) (leaf 65425170161715)) (.fork (leaf 65424633258023) (leaf 100613300346931)))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 31339772813353))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (leaf 31339772715033))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956079)) (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4276549) (leaf 4342085))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019)))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 53331750412361) (leaf 62127843434569))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (leaf 51133264076821))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (leaf 4342101))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 65427317907527) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 66528440164439)) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 53332555817045) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 866625127531762202371785605150) (leaf 4292959))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332555735073) (leaf 70925010214945))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 64328209031237)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66528037642343))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 70926621089897))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 70927023743087) (.fork (leaf 4260207) (leaf 4358511)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627952005219))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727597867123) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4276599)) (.fork (leaf 4358519) (leaf 66528305946681))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 91818415939715))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 84122371432583) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 84122774085657)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 4473241))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 102816082665643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 4555181) (leaf 131403384971407))) (.fork (.fork (leaf 96218744217647) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4571567) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 105015642841239)) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703129) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551768223)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 121510330736837)) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4538827) (leaf 4587979))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (.fork (leaf 134704738771029) (leaf 1158785629363652716749034520660)) (.fork (leaf 119311441764505) (leaf 119311441666201)))) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)) (.fork (leaf 121510733373595) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 140202699612375)) (.fork (leaf 140202699579599) (leaf 140202699579551))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134705544192197) (leaf 128108608643239)))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 4588009) (leaf 131407411962059))) (.fork (.fork (leaf 132507057873069) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 140203907735759))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 140204310192311)) (.fork (leaf 4497955) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (.fork (leaf 141304358904001) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98416558759961) (leaf 137998977949721))) (.fork (.fork (leaf 117109733105711) (leaf 138000722780211)) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 1335307))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 12885426187))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13690830883))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 16107044899) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 105565330604086))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 131953610063926) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 113263388508236) (leaf 116561923440716))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 131955220676686) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3596299) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25569656848))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 26 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 34293809168) (leaf 2433171)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3285139))) (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 2236451)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2695203) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 24764596270)))) (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 26912129076))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33354580020)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 24764661814) (leaf 25301532726))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 33354596406))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 27717533760))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 13 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475630144) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2695235) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (leaf 22080487500)))) (.fork (.fork (.fork (leaf 22483140684) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 29462462540))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 30938873934)))) (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 26912407638))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (.fork (leaf 27449491568) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (leaf 37934560485379))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 39035280089091) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 44535120011273) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4342031))) (.fork (.fork (leaf 18143082831881) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46732801155093))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (leaf 4227349)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4210967) (leaf 84114854322197)) (.fork (leaf 84118612418581) (leaf 84114854322185))))) (.fork (.fork (.fork (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 51129237069845) (leaf 18144022454287))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 18144022437905) (leaf 53328528793617)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 95111044505643)) (.fork (leaf 95110776053773) (leaf 95111044505637)))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 61026184060943))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585063) (leaf 96211495673895)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 96210421866511)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4276531) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4325685) (leaf 65425170161715)) (.fork (leaf 65424633258023) (leaf 100613300346931)))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 31339772813353))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (leaf 31339772715033))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956079)) (.fork (leaf 35738356162593) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4276549) (leaf 4342085))))) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019)))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 53331750412361) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (leaf 51133264076821))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 4227413) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 65427317907527) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 66528440164439)) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 66526426882121) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 53332555817045) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 866625127531762202371785605150) (leaf 4292959))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332555735073) (leaf 70925010214945))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 64328209031237)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 70926621089897))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 70927023743087) (.fork (leaf 4260207) (leaf 4358511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627952005219))))) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727597867123) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4276599)) (.fork (leaf 4358519) (leaf 66528305946681))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 84122371432583) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))))) (.fork (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (leaf 119311441272983)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 84122774085657)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))))) (.fork (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 102816082665643) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4506029)) (.fork (leaf 4555181) (leaf 131403384971407))) (.fork (.fork (leaf 96218744217647) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4571567) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 105015642841239)) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (.fork (leaf 4407735) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703129) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551768223)) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 112713432342661)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 121510330736837)) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 114912858317003) (leaf 4489675)) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))) (.fork (.fork (leaf 134704738771029) (leaf 1158785629363652716749034520660)) (.fork (leaf 119311441764505) (leaf 119311441666201)))) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)) (.fork (leaf 121510733373595) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 140202699612375)) (.fork (leaf 140202699579599) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 129207986053219)) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134705544192197) (leaf 128108608643239)))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 4588009) (leaf 131407411962059))) (.fork (.fork (leaf 132507057873069) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (leaf 141304358904047))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 140204310192311)) (.fork (leaf 4497955) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953183)) (.fork (leaf 1262776220732490710621275799678) (leaf 4432411))) (.fork (.fork (leaf 141304358904001) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 98416558759961) (leaf 137998977949721))) (.fork (.fork (leaf 117109733105711) (leaf 138000722780211)) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 1335307))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 12885426187))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (leaf 13825630286)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13690830883))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 16107044899) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 105565330604086))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 131953610063926) (leaf 12885450816))) (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 131955220676686) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (leaf 2891787))) (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3596299) (leaf 3678219))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 23690608656) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 34293809168) (leaf 2433171)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3285139))) (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 2236451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2695203) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3088419)))) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3514531))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 24764596270)))) (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 24764645428)) (.fork (leaf 25301516340) (leaf 26912129076))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (leaf 33354580020)))) (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 24764661814) (leaf 25301532726))) (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22885695552) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 27717533760))) (.fork (.fork (leaf 29328146496) (leaf 29462364224)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31475630144) (leaf 33354678336)) (.fork (leaf 2236483) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2695235) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (leaf 22080487500)))) (.fork (.fork (.fork (leaf 22483140684) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 26912325708))) (.fork (.fork (leaf 27449196620) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 29462462540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133551180) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 30133567566) (leaf 30938873934)))) (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 26912407638))))) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 19933298800) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (.fork (leaf 27449491568) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30939152496) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35421459800942293848065,290172600616895098206425091,29856974738307892275596510602104837,289787362923792259055307651535326547995,2795589178279578608743152335584827031729545696354209435679,43567507215594198805125342282715169,42512821916204311943080085215842339,180786690887057399296261342489443831845,65041907921175605201674990179909239969990794612781,3763488851832612090560235606063,180786690887057399296261375476134842417,4536095224758256227553485590578,32886730854116157514563312765433374896712696565814,204715716399240931661029344854877540411,43567269502090665129625028923592765,252573765581478272060221599536183152703,196739373710084838569004015051107209281,3169205089899514502266808700997,139864739910,140940972103,145237708872,3644650234838908657026756776009,35421207669742643482699,3644650234838908665822849798220,42269670743487100654289191162679375,139865002065,140938743892,3347527697054309484932488564821,3644632100508856551023087980632,30507200271690417960916900147597403,28337441763843861024861,212692057929625910616795628322530791787,329668097554835392535778668967513035116,2206991148294064896001969964121238533673771585601999573361,3169281252668872079474821173621,196739374274607258476056057037340283255,3624840776063483376198047175034,24015492156778941693797094019338619,196739374185455023761037313553412002173,24016036828635119678110564402598271,24015571433298488652639064568369538,196735561181581219780415100482062913923,43162096766047774152942870219264389,751328401830199965595201289394025873053751355124289926,34887626399937359663897861271523719,2341300877964058310528334680080217579884936,43242750948432238402841872903016842,66265298808847388578187,29858083935000943687662457752916365,30830530399284353119650688324735376,252567355894381476621443718037472711058,285804709538530755002259443106014761363,14485701099037457807433453969033504505546732058998245825014252387211964439577524217394898980147604,1670496333076907193703525463303282850054207637307036330030868086383243508983113651411027595669,1572718606212851839850187626743006347132494891727830375192975990660593664048503425858812350870,285803329829594543882776625237187826071,29856945013238511299349896722157976,25962722349988821341376621411570075,265862395022569459364472591800288678301,329669314667782341886507307093751009696,265862232723678548598829143839681810850,32454242362093741088905258800255397,2911758290802637286683556647334,2003742094175831478059071972453712238383530,25962752089563983969351706162401709,25962682735907564155164629111148975,37321971159045143031472553543995825,29856945013238511299404873109770674,297767761025218769955777781656116531637,297767761025218770251015761027040022968,149533594041,140939268538,36348603640774365979220955191316924,25962752089563983807211123655053758,41657524977320113908159717963498964063937754141122,285803329997958016003047179914728378819,42594189297145527381072347183256005,4912455596463820795857493037510,2269384910119246081353996052179013678212097082361580572910536024339792068567564579373534253511,212692057454248473050364196373801210313,41945152189828673927506035142103498,10544766670265815057580245487241964792448763014180277588428,24016036850396227171037260188619214,2733473160643470340087429075407,30830530399281991810323858977591762,30830976061325863755319076650914261,180789044280418483373714350468254405081,3268289863133308068728265839066,40242687689799242288995239051301341,4912454387537965143628763894240,218009618434841479800169116966624727522,2236792334497894303973700921164463627635273588062925592900357777150121967771351192074599895524,305741993383089884747231710163694391782,30830530399284353119650679734309352,305741587804222453912633502745214980586,3941850149484205748954369036779,3704068939758483449699226030572,22392612138036380899976930207601133,29856945022911245589494672979956206,249914984625692740376979467473628991983,24015571422417713554258430401974770,40242836263157024156072184019194357,249914984625692740376979467476850610678,180786690877146625427060612515202601463,25962752089563983933327306921513465,4679292694565702271783000748529889750829596865841473821854351061319966151737914096105125084024267938371572221,32453915510862602248077773164024319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3053098623148764860286694053324716719141611382006659273830037224559835374850549026419907825552135333612250478837294084348760415291891399125398282099792146649949592353293970657819561634620139711393805518889310310218862995587324760096503278562730776296030733190783091048640642166046974166988681119866055422583547507571907546259630574208624742345353609020380169406446179733453478587025678276480645364157664842008034814644720831215494600309964319430504612577058790356230969118456745550030624082452127929666270570915305091283176600055371141314207873416511775732092076629969279016427959648367444414405633758800750942408734440866586717181681311743246398609376899310451846197587292890385212999213069263088801226488289407091236186606063449395655652904851395084856093742243795409727988909888153273802115876410503995132923731635303986495662565290327581503170580735476805337523268787151542507005110583915066036258243274780771533532780702810372684042178635077365348706937813349168001176068552775623361535064556917754864883861920638885386764029661937949394029744654867460302362557480132543711362694004541163768704970577190166032876668703827273451813003040122763443176717342670336678743389452369265070156157094788095849158302308549125329618997579750549629420102162501825983642200550341292133820991035612240603513574256869963694372407658358139388686453105187774411306278448577926343826070573935166499909767812038411245790828465661799751558580950180991524445017322791951923722431872139242149833547701317564485085219811714892165378693298604134895385827130713332951784891663409804969820675003557078014511438410908158532403018686645727605136456372893821891625529527502688507041880335527176047293688410884951898438557020055644619746185534183564575129730732138815678687624905178655696625012883261026913552626806092463722019382178061808089782784930378098073009113138755135436456483706052789085488386381359768967396250984157451327680526907958169179546942256093758423524425403789456618234071529601176574512977481644499070754190544302909728304576866687318974457934927442502532121672049662058760407182396022586451717757227461565153824009859709083244246417360274265946257165161231510516084873704800989119125258058824321387356363215125456843866816176340824799461554833585656587073695610472699490191986632739703415157973734472310139129082461386896184546112013932297011101464596937529238539297600197026813089693041808665437897613509646638626733816282520169619479959626861760121249562962420986522908638292976681170640777254015829084988924198279968599158197853356369279575070728895672233499454475547242931211332738774076774497980315879441670453908515329694822678184355052628357399871542502161529390590008174956150205784411729941821371856938304889977342858816208492512793787149444038912573959438897110861344213846446036708555409495139537833315391085096051296700827840162968152316239087077864894057421958561825250264065289141004985976520976177299806797199414062534661272826290441722935792021761736473210859553463452148552160793760091999661937437553050877011854364352784406098295485563716201915980536264462384910746520499439142921452244067366696046843349238472113137999556235440304599964629507485921669305310448443249398454658309550412258972124178725628385301120232975921162982060433732438777796904683577690912894984739828478089613280430)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [42837340469862738669863241236419078,43486615319706200879726026239840776,2232718262545225353513616473304271222504412913958834735206442850405052747717794582317645271565,2249014550355901242203764038811546247792824661108162225211531973999887798115901275967112450574,138791064079,138792374800,138790015505,138790277650,138791850515,138791981588,138792112661,138792243734,138793423383,41944676733798531495709248820711960,41944914447302065171209562179834393,139867361818,42269433000960491897992718200410653,145237840415,145237971488,2204199758876542526593405790149913577058450093764270612890179529960451866975137804775665537569,146312434210,2220496046687218415283553355657188602346861840913598102895268653555286917373244498425132716579,140937695780,140938351141,140939399718,140940907047,42593713841115384949275560861864488,142011306537,142012092970,142013141547,142014452268,42918232394773811676058716882440749,143087669806,143086883375,143085048368,143084982833,143085179442,143086752307,143087276596,144158790198,144159576631,144160363064,147384472121,147385389626,147386569275,147387486780,147387093566,148457951808,148461097537,2253088622308570192663848486671738652923685335212253082905446900744957018169457885724067074627,149531693636,150607008326,150605435463,150606418504,150605369929,2285681197929921970044143617686288703500508829510908062915625147934627118965671273023001432650,42269611266746657269405941041074763,42270799756893072633023721590886988,44542112777886345611356556604084813,45191149885203199064922868645237326,43893095480028267547037878207058511,44461220852975272587126889360790096,146230658288971620890431637675098116689,45110416416619516040888584421904979,44867027501375695995801217406472788,14485701099037457829699911320842758262222425910449518622531480593666123188024367624220295060099670,37159692081219635016118158491750999,30830976061325863755319075576123992,2931578632419250345192301826650,3644646608061341711345616720475,3644646609242095408873055228508,37322020676646271670718814619046493,32291636424574613711617968346075742,3169281252668908119266956415583,3169281252668872081673844429408,2733434475017242671953838477921,4437010451524426632295009489507,4437086614293820249297304687204,4952064843050818288247934423653,3763492480381300689683561189990,3644650234838872628229737812583,3624840776211147409582806471272,2674044787859293618926168248937,3307889435804919377075756274283,4674761435005335321266385850988,3466384448673483194015612342893,2931567749578026538715247284846,2931509719957967308410813944431,3248480404358026903089242706544,3248480404358026903088705835633,2753243933792595895187973280370,3347527697054273456135469601395,3882421773157893877671758271092,5051104882929962842485103202933,215350837716757361802056450171237143158,4833217761362263787724288037499,4437086614293820240499064181372,4437086614293820249295157203582,3169281252668908119269104423551,3644650234838908665829293298304,3307908780684086572791647113858,2931567749578026538715785073284,2931567748397308810611199840902,3248480404358026903089244672647,3248461060364195340917863092872,3248480403177309174984658391689,3248480404357900795702069695114,24014927634359034497631122274652812,3644649025913053013600563106445,24015492156778941549673108507726478,40242687689799242252902669551702671,24015571433298488742719854550979216,24015571433298488598595869039923857,36348603640773775629365205426770578,40242836263157023597555461481075347,36348603640773628055414814773613204,4437085405367964597072870511253,25962722379003041012127721604518550,2931530272877618485211369181847,24015403004544226530929624579445400,571202721504602328098510833560777557474316023662289272920977755072452608559384614097276047149846696661658,1287202962678927056298359362745851655836206944544625307,4549711394572603867728902718383357571207631519,35374939035030261663501614721929891,22392701337419202919728546404504228,354244615838900883189965544579389297318,249914984625692740376979467482219418280,353584789282056866021444330250694628010,24015403025096113002293316307948204,34238985495089327314007140776121005,36347989618887365047954577283879599,36347989610424589072672802137445043,30830976061325863755319075576910517,252563705030931376126233574522846286519,7239232804119049745371730425634590856876680098575943128531986326590144,354247131342993247830427383323773178562,249914984625687902164817707546600706756,2232718262727528424235165535895260857161356586532934056704522550901253134198323868421272474314,29856974740725743986936147869995724,305740289611161949215212099532488086222,3479275619725248328983523385117586881175982800,244591987919657472651178308204752179921,212690516020761455292052988652118086355,26611719851690145441419647567270612,249914984625687902164655582358061945557,249914984625692740377231704237939528406,25962752094399687247816819930993369,25962752094407951443202838046872282,25962752094399687139712835882324703,233962301564917945138872997732151694049,5620408538847735341439116704470729969573630692,34888101768912445249923409650324199,265862475865002155865607695309296112360,233962301564917945138945061923259388654,233962301564951795799709984695933473520,233962301564951795799655930503409701617,18290428006770486095986261462246433708900642446383018960550883470735140122082310738187280965538546,32453905642403350847595833979310838,751327671079381300143742187551609514912241527158018808,1481023850745019875295676635358312045744889,180786690887019922300633359198328099579,36348613619248819020208301852234492,36348613619248819020188510105637629,3666789717468756055520180534594975302442822852179804280407148453794562,4575714142308980684023291908868,116933333724601831631168808249794883836862996288261,34887794776707664004217072038155014,2931567749430452586125570872072,1723459268461603831946505051201926682241545815542350672547407738066457422776960405771795927819,24015571422418008684149211246236428,249914984625692740376979487273428685582,30507200415553623602797892219966223,212690516020829156466243086382749717264,2901980534962489597410538748409165874565906,25962752021863252519134941309997845,40242836246231619437187652528804631,108163253709872121097190618865302575331717933470489,2931530272730134617810258924316,180786690877146625427060645501893612317,27098388734991847698855393933857567,4912455596463820727671933408034,2931567750906282192812317610787,265862475864986437616253205729169937189,3248480403915305045320213467943,1742442458415276322546730454003616658527020,233962301564917945138872986736766784301,348928272010818129802198241841128772399,40242836263157024156074383580238640,341258444614200919313745958197302217302307576102359858,1595459959802725429652189596414422045134519129371415348,3248480404358008888690196353846,291120890849837898483242083660603265848,36348613544293647046401456796635963,22150193853620193253043289729536831,196739779833637423912041247776539153217,2703812178204452702422282310467,397739251164516792961962822,19148842992262549350840910433325895,2814859607507293618933214021940750292456267,446096283949101959950209870,311059148814575586827084950650304992080,26611551472501694385977413647635282,11683460271360928952060639893885781,24015403025094932410672598896251735,18323802804206750138159796166531386721547626540806399945520788861508689988467926898094797479842649,233962301535207383458027994200604152666,52093929536524157817694,2204272368494195059405378142893929212451172477228004547506180437890784036488994353458899424095,138253991962742876746046859520825103201,2236792334497894303973700921164463627635294541612123013507481369610983978303730482794528346979,571202721838435872894527588961016174329004272103101871579915762825447287144989215403747417171211673768804,2204199758876542526593405790149913577058471047313468033497303122421313877507517095495593988966,19148843016445345784024781799428969,291120891097433160043116039172976743275,354245183993966258135752028319805182829,29856974723800044570495402229896046,218001829662727834747198721987784577903,26449272401930184010181749831209840,7405832655303098032851550218666524904986062293192180732786,289791500574969112473386972039515607925,26287161677905389708484784760656759,446104400660633770826765176,29938074632308680851132003371258748,34239015205649089571513020943799166,289791500535351403996074101564446774144,79197344641,7258713083013303670230472422430194903333420135508447859588,180791640716103037802978328794078909318,26611551483382321910427464744833927,30173966183649119004633762577201630279690050512756167113147159620184106454634962457482,233962301564917944400877120798183134091,36348603640774365979214358124204940,285803329829580036330057194135986017166,29856905399158139304706844298580880,25962752096817538851017280993006482,200727545634048443732645679314963469204,29856964834787577434037588602557333,3644650234838908665820970750871,36348613544293647100473241506714521,24015571384941013092152927922164635,24016086405474498940258565040116638,24015403015424706445376282910921631,29856974738307892383735682780533665,3704068939758213198527815979945,271180037271499730046202059479529034666,41965017434389698994899431035885241410077246356048445281603365106438443949,30507200263227494501776518104748975,37484418605178179447915184893924273,3763488853013491957046961410995,25962752021862366931282223063634869,24015571422416532836517127920325560,353584464743682867896637870471059149753,1377018814961397298710094143134070100016189727008232378,3644650234838872628229469377470,29856974723800044570455812294874047,289791500624483086086589599843102626753,29856974738307892383735677411693507,4437085412451604391172205089732,40242836263157024156127160138372038,24015095995414188626730668753359815,4152127990820226573958276153550868164364326363594021326639509989856201,252563705030939839788697532302248219594,40242836263157024156133766066607051,40242836263157023633650230003930062,354245183993957794326849152608494523344,180789044280397931634582743388680098770,25962722379003041012121123461010387,2047303554053635309039967933707229289092052,41378651200962255605622568215614421,25962752079892577412450068075025366,249914984625687903935993375595938747351,30507200263227199299773161467581401,180786690887050145888953636101090939867,37321971167507476194809173950993373,348267877318712142683245419468543038431,11280538133259982205459231384879482356524236259778277807072,29856974733472189069193388112516065,24016086481648780129022466124452834,351586159847331051444157930458828608484,249914984556357215335558168633002398694,353583896776796470836774495817057768424,212686865157322237048653658938628543465,354245183993957793293813470082250150891,359053624936848659371365358,455767690506018993347859442,2703702151933648721566110946291,4912455596463262281318677255156,24015403004542750683273349849846773,35374384433056663080494796507845622,26531462010725876713562230946695281215248822104707184250763636173573175702121579910137,3194239696464056703217961404500226393836660516834234531438046954115872153799857149,249914984625687904230979170984479331326,196739779833647096794445792498436805631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10538619836366869974012367152942667821524857673170122397804680626875258303101690710837837236791214935924187487805289599844089234547471876134901429224829070794203732593634560272564784692807273476694419521974275983510698777191278499166366686743975170379658077918696785045881656918164942620060248745630222648822192657042248633390026727553230028076858547269278944957502976012400376208670303132283037564978524156232850142246761642113762635210879225534726173523291506080136950292319686520876134493120899131040292332152839925124874766111519618206695440280893281017934478742208443295043549341634899428742315341590336337552991841254851622662172834962156037066294275122796173174823190817719402992282038346960021541766757443738883001700955282139025649658878572297263529712232903153101569770424004517439368690066588991787972474407151677611162422742778325754261916685553481002076712347804725264373571718984413671534361579020062197853143159016918104926256146371568458654426985504914336231259452539474862320798447720392693604880827530377142444878436012358311306599206410606259557358869738833977742838622336102228817656063315701570767312427495492787508406584946817913912808914762632733016932779954993119242655777986846177153100442136536845969206925320851194022748156596410623764150147673508993735451782444308314195027184717888987438341003472831718279301809813276029595025044178372526661155251699819704590417670697880452408608527292817649416813524060530349732255046457258771320571015168857272537294341715211183261910753215726326240809423503335247430943601670965284759512939683373521930179572300548352347046798788126188712869601684419742818968266967999131356759774545606018683507888067397185185315846721767097809612525398248139387327084595874983635180337323870680691199772808185159232673793121224283742439695322351130221565836430633322680810075037523266023045382201340505495753974993689648565256045543154293488398463678908114408149201083585966222136942452123415945671606591242314236981738529793197216763858683673285605562052306492253415208631110931908500188968348134468883186865135117179663079902893347898796178218421149523358510957661669484234578370852199018728143533529869943098848513786880664155064429289704884232884779324941114118024800237124963128317809869698840619402448080758444507800694648604102414127239439147892202320366485677183690877553538176616166145975829335906964953202390145118518400526058501796458428797996498088915717872985449148538127007975508632352092757027920143390903424600500632674097859933575220633077821275483991626965289146031843090017228812280286447315058931857756150346697531770956415050338277689706818388271196326919039303056405098950601202937544603903886264940058471278626914541858327285287314092248985796765448634507601931433069283809817678037594612770220502246292984614137301854442792978035812410402523964078149140197832297096330396027787300674754365711420534361250563887864824250266511664715868855500133271799302617712308974547487263049572467765772960491052457208772358474892775917076356054992413708943594404573530429769835612683119460858954192982668306696267824152429239726123789587456405432553310656087310989704725813880466313317947654899764389211387221463657382370722361633713230425852658216267636603934351971836489798280819013513429000832827798591468785720723004627288049915752128217157235859767717824188178595738725595370950255272862734307498767832917877223706641134240514151380983356405767450530639150155576270717355587037109453477745456160105063567089202044246087397103887976979653038464481201688216757325709087660337120559490903095768169960880879227799263200461077389125652988221047231273250996078476045288025070156706539726999096683128857249225971674475382496375397387082137834369800583145030443202722277581014974050555939362189695807033343417754863078547682870091658033439839728555021043438592646059635945917056461314105100367223860928641885103595558623478761851396963388552022112960910295283008964625873418716626503670160899519989177114085373544113499051194134860329267350052413306742637620234678125289427885039110255211507501110352740391509231292672039975631870236058427893350511289966277033577832784923928072416396473139668233308965333631666174640644613789171104752111540125609363865841241162768789566515987447230064878046796629149698)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [196739779833645886687998519554443842560,249914984625687903935993375595133441027,271180037271499730046202059476307809284,271180037271510610378578591138880164869,875483956664287261225967253988739742503562549571590479024068039687,29857420400348812579478538015904782,22068687851210498055109441380160528,1601237109881534645057945866380737641387215449239153482701881956951555002245190139745379914769,2931588303825807262225699214355,24015403025095965428340726094664725,19983809010063978008470333803460392383122150427,2047303554053674929168215959717538937738268,23853846944154740722340333189534752,2700778631646068291820592459300206359778354,36348613544294975410161736666747956,2901971893276794588750624522022908462208053,6253324183805625990548447134928320560860060907995271566433,26286993318060046896767398479762530,289788985605692233279457030375621661796,69726894714917276379212748237399604183876467732213046010861542367242750068284254650546392474346165349,29856945022911246021895213595137126,196739780002075849433127916062397174888,2901971892952276043554826052449351789286505,249914984625687904231195361362805298282,135596509754625869021627462265931699307,24015571418791378817263514471896172,291121621264178891503251301274023040109,3169277634155644630609611986030,196734181581587359190634474882099352689,2896650335486922270927977336381814061732978,25962722379007763540757770020623476,230707273534163673384897373931575675159862882888515597090389640056929583174793,8511596061656044573571273007851313643633086957866265720412118227975982403886049997000515867186338,2525822059446141796254522311335577134486967935522488554660,149835186231463822098274985213106313808509828153575781081376595322771905760822341373303416825288168614,6253324183804733889957119020792692818629075791874695402665,3248500955949368384789242483883,1101598103331327233380693813684216313742236358567826609,24015571384941455868053897580418227,3169277630613869768457377846454,265862475835275876673440246468148991276,1889953984791868812369079287298352302755050879592568775171964600874235901253883239,6253324183804733889957119345350889575631712604080139703657,33103002145452433817909320525550955,230706942142502538005968248520026720827957277780865651868751281758799293355391,1889953984791868823890222634541140742902933562970236352026275229339782515943118259,271180036974392908297564157524103140788,271180036954558061341822885191557486007,33103021987555305858152680596968897,296522607290625565303676606643335693797805485685204088415631255812946726842684493356354736189377506908338835053525781067574908415]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 116087449633430110368454871677506616953167191184792324802640673480191086849496809737663363594707161142778833347623944109223263078481141069058290118715545433139365692408473316090439992057898949303790726565731661959311892850662011276559879092443679987522951482218229838502049654205292149139930608399956027043989632621290325215240161090992477282995254277207581841341442980157775518801389956127704927082864639633818027618624588073472659335719833179671000711755286251317957898541405563956877330873554110670780102727258091991193073901133727724076144002922325564007969704260155483312228788274997039397156674891324624964593973672645872128057368066544078944255582533361016616044829166162001208789727827867047488121675645196091077627802119925301337301406654050772182102931106098173535937707531972812169380156984195171487155200996781416703029684026017743302127186115866182111398418576314680952312448532250461973176221240922641863000394484099211602702704901194587262090545959995580126492818277103975126840966653131847196202196661717050927346423130465921888567552405716654030535209761239382248788464047187036237278730002310707548560840885567568804149614310742795695437686024285917325435243100340849111734770630827511534722986658327925344448968738277117773619792097505707871022463060691514409947387968482467364304814494683117073922757614508913855415726300074785106636808798697093595773196068109218841334858504740639903564965084915198680310939153326187352352832403969390058292273176197344332964543937320644411377561172228949109672425233612171135910772825985844658621741054362356483328517771547353367627467449053877422341579759750831075700960236348852526833687925063032754779845799588457594561259344299350438956187683627541401927740934159206233776552479479867703002750189745214146735159854322293069839851686192832049964547661821002781528112117406410594176544319872692655843446202372344822496759611480121122061377539899599350218529155229883107469321960594843104033846993856735260962974580701842245189547813130728770801749637576364605097673948102851422771105397287987525905215291715701258615162289354325871973770540792186957039649147292670070458772738456193185650522042705777384972115373744368100043839394086674063562828866484882894275444644777435573056272644453666522969812239601288957460891509528624999466519388502159103576876458452695381296024694983211826216957792689055079548443262093505198126681004538464178791221591538880929941560971187815211079542585969285405382175021532204632483292882270546361663064754383373607868808495612499823143862261471604028515943093546642316091976332152989218433068711902756933018825399628373187118515430406700788911919829602651803629194339235690936610000365603708021162254153744012359833705943539001146318741562601733073703231036313000156867008149305155681174044965609186900113635405309480943700172410551566292002871875174412075927366668952779002748945670382735169530499126197478453593016680544944956363647307586296972826829665819077673954946301035175282479056)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [271179956003212031039557772898600752774,249914984556357215335738345605862004365,16414960158396883624308122157462081696673568400,354244615838900884223001227105633670801,35537218121317955232211248051066520,3383679019506195164679838232448158383390542095068301686511282872751771,28559851265248772599962280142050973,249914984595977343288292189362085074590,297767842768886324823232579614715319976,2814859607507362968965365026380577339709098,271180037271470711399096520520044910251,18457301993951807018302246802814883044751001926513634093782518694326549568369628149720980901697196,54455112777958980425389,3683345481402480312687125245176928135961383044030231565489362941470084882273244846,27422946905149826026989546490664623,37159692092101738334143883918808752,1426203646406363384273394833073,21905774902143333542426947486848690,23853123972658047252902510973785779,2931588309728765365812755437238,3169277634155644652601455580855,3644649027684030448490648082104,3169281252668745956693143197369,3644646608061449813135206028986,23853846944154740722340325673244347,30507200268063640285865039963526844,5427395123654208079483262867133,5516497788721093635854842369726,5159874335076400882013458011839,5358043881839388128300522247872,5437269626206829298261298419393,22068687852418981315028874801878722,28559851265248772599960081120138947,28559851261621995051026607250609860,3248480405686318590380841637573,69726894755668441515445262324342794717896029309460676221504340131575313119177763390053199763503945414,29856905399158139304706844298483400,28559851265248772509870494774728393,25962752094399687139728229582411466,24015571384941455814010702051972811,29856905399157844589160423312758476,13247584645229733836846057142770467518093039309,26611719832346299201820073306658510,17850422154415481065726518270891727,180786690887050145741343654714395563728,41657524977319448158416254658033963592196535981779,1256566527256463080393750812377401635129423066902952673804692223736180276772153958228613396912147404003029,447606166683197760683615782468577704922341420401486074406953391833,48552154674371923908314,3238703858731186122260612662743562550452316190945840508029198666374910795581593307,43829788191502278694620,55635704398676391728861,330041766593454182076880606,27422946905149825990960749471700703,26773830569670458128924066040616672,16415090908576953839179075725307866783522526945,110355506171332270396523925940045996997198638978786,6669938462343471475432667843990904493600036108279608350435,107872386159347065404812297706829627713147262336835170689193700,41965017434389698994899431035885241410077246356043609283158967218520299237,8440646110385987904225100288473202768628913955342055980159726387825344999243444667179886444944311770230658790,108524213413721982187621044777635611778373124200174,21905774932368840270103697900541682,24989711405600417246976269611570937,244588337076039802588686061849445570298,24015571433298341060680873818593019,24096740695467087333124574486206205,388070205934956382462777088,33103021952493062383989320865027842,26611551472500956498200064340236035,29856905399157844589200000361731846,249914984625687903788257317617523234568,70713219074792993648639843383544689585229803632492529420703499,249914984595977341221968587545823057677,11061866599845210613052804699249492737210455839,26611551490636024402067829469484843,2901971893439123215611988925883110001841996,147921341847278685207447376594418875995230610415491056263387131445121475572988467649296485209503536973,24015571384942783979584009139689294,30507200271690417996972081419130704,249914984625692740377231636070634526546,2703749302401941072917420939109,25962752089563983933311912147687270,25962722379007763540733579691071335,26611719851691621198959957067962216,8511596061657258882452900992131965492283628792357372428116716841279724372384163607038564858173289,81323424936646514780502353166829542492524047425619453044811739253253211431999742838756506999145616081450671642477,289786876145961771415217476801295685486,3416560507799703798431217695716911196267448999360595705942452667915853031582832498,244591987919657472651088220817162934137,5318747734346473173986278741886,1039013191120270827102710936742102056810945466965552779865392770454720291963653076344463529855,7339766774710753529755082983488865529374089484956687818385139689068472338856089261537302520963941950826846080,8511596061657258912086629579913246192950040232233826845091991395502492738056467691402248581126017,271179956122054274810954279288916678531,1878274002845327845224455986107091940276108769263773246380735531978290274262840837378685376390,8511596061658291036464114584644032663931164491454392348722102823964944612741416416779813888563079,8511596061657258971392085452049711798129125452307526783656499471899755789245578413711921428666248,8511596061657258971386653280573806065657670481858030617706412601228655311804722913579283756717961,1039013191120396866798913386330974696370261675638538394019006827731471187309459643517475329930,8511596061658291036464110829918772128603267691757678494449355912925731509419234572286808222177163,8511596061658291036464113922076383372037040897717829570127659388658483284384307121177488403830668,1030352308396727033121856303095046339420011030789882784847601891774189668198607424506857545199890720724877,8440646110385987904225100288473223576455579428889249459827441665165700652314579409546378742437452986628282254,8511596061657258956559841417027824904100873601789972122752624981457924242054459686194423170963343,1039013191120270827102710936742101253145763908239581235014478180398179455358957577308544800656,1039013191120270827102710963705341340014271932707153347212230486264432708438486499967606298513,1110983119115127993157512173290308516513717076013661704410055020079474145923964305421741390348348809123731,1110983392654980006476362327666569682047137482244056400973105987663276959850254943534712040619088164263828,895967623866058780487256069437743777206909400539386668591456989932467900462930941834338459461013934806933,895967623866058788943147359426562116823575679101017300665500312946539394160923166048567783606357751601046,9101173711791128519946339723594238126321163664637255867171669241777030855435928968914436815307058155536619415,1030352308396727041576594192726413488118653217378234998019135175714110195487597999534065104092067962918808,8440646110385987904225099863514408829831528164453617822072603119384885231689590337613853461626390968916875161,895967623866058780487620312444342390219470292538373037830426338605511158022169558135879127508049614444442,1110983392654980006476362431460608297843608687824244736456109763918263136269015851310062168087281566586779,9101175952629596213054361038525333934975635748589552065692949703304390264342591232831560626544395304673843100,895967623866058780487620312444342390219470292538373037830426338605511158022169558135879127508049614444445,1110983392654980006476362327695518035815539058308207379283084129494716951305827991355026920502057108608926,571203542524741498771606304383617841123113894376993284959054600791289306961663939034604583888649063602079,576292673443120871760607761383465943436123632630510893974040988832299083094390016480351271553901921607611614289303456,40888108580347251112740414275234537766345743571089466931612400571667385219105819657943934667522470610295001814945,4640544229233920619632799615810052037250372386150045945313544232886338394970618042637970769203845637921671075146556872610,8440646110385987904225100288465812882744391192382140916786885639063091373295978413447853457060946546331326371,8477342088241829056559017449545398192230380251378268777778990368764458257427291315476481553969975240893241252,1110983392654980006476362327695517925387597509659186780326990333062309712088084436628842037901669527820197,4640544229233920619633619901581440539250452149329643371124055252757439673279676767460424746022911834537897080805505734566,135891462873206274092678132402551417456222569742223498819575777542256221190144114453218789090043991975,1229689590450551607860315006295910530588217113362308410097292487144790124051208205529007925374881747802024,39593719901079664444592429204674474,102286268331,9048371541767018642498961886928035963296181382348410034098,36348603640773332799416643804239819,13202983128245516506623520665225158532456880086,25962752089563983915312908680468455,4437010450491282843585693620205,1481004571746467196229691425695015607834606,82523071487761766576928095638971164315251321577142678598617376281429397438535196939607514564602020471544674883567,10073617124970918771591700045842179766745712753981234240951175757045992877993703598340623105486918763763832816,27989308505313610679936851094666639886780919223430881494839733869359105880293329967099,886073374391272427328002787114588820854495005517289471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 94451245268062844674619602689089214982745656495849742717077673992263149737173412523204363090393399735143110543910884366963833290659754168170779345449991726674640763641950877939261030804522476637893399992134484100174349952158834703840646616547809873856646757555273831390062775694478012642541541287943286978824796980815446649201601242546154255129954578414060623336098494416024080377274828217674499634640823497704942857249959958199598861213255750845750074618340096562857575308707622794300729689635339702314223697187520804554488569119600542894741346354015327066679769785974694455464163080469529186456949933479726611205881196456795615983426951020801002753317435353982744515520191925066670407485637887508927854271847487621583397663393798491809715563776984425050588651074504870708869642570325318202889109181687026542668161492670680142578163393865600643180371836557055636281923520326837968961002386261501402836493009199428801268462406321918530187210630485498907006746945873769436617371775811557726029941005566668338106052163754430323060008217735262339515086688649096916254596926708547511874295570674061127947843232979966143434932623357468442496644988189564725246555900571448581571679973520407596351674921084772590888697070220018546482248476382826381844901775504148820945574506526007959199185179432018462217946370851915780086772095934960866734810232786442825125520078500347793514089837241482028144357026295511445215182857415339306341247378705746465976095659552918601701165071549791584258266151424400931420789221905108253312360188397910703411246403088503901424537882472891950468835956865678626820321082158112901679470408355445861028488838385789707681589388994873412383744394038799538903018354335121188950619560983228144992911789152487441085870151896425727000816768700783778338431872026448377456749680885935277059342031127559462800780314047399283121158161966596900323132694814782579517695425777081483907694068993241639456188514804274192980755424688178577024823077260168120374470971240812897661727642580397022047823683096935433867109907849604616551975080543550275413626944070731827824441072016199266671568601992135905741864845154604220655233229979459725902577481108243004796991950195786720277096480184811504839121427571534318077712476143820422940164462967526216806049718969072835823152655104448863354915791119436096865289683799571682561725653077347320833297516574206052048935320417566300584125355743066497704867841642743123341054397965878036578431987747057271184417717760726974084201787784036630248605153499677700966987779922075843107435318400561649634885233797590265095494671733937061143290901928841064810522480094271870930290103114474336179323661982312944381071627097043162565089279581723381733357656766630282877934581825834100892879051774009665027343865171782467194881987276629298512671664940228353705966071693258651402889034417661174490718577372744851704220189900110706375184670158947642470767200017263602444440708780197693526170031545031101117971736021200466389506219296839917234975008275669065837476291315224834738442168707519007882898200743037189263802775750583237888127209417445801703559493933310941278508148948382428370785742320244414784639545079617764975493101189616835571695345786681480173658831029654039239250862786303972389223583518173730804138689302895946708345643631646308621607191828459210473851221841132940562173254287095170783549449345941571319247108161551939520177972868803151761734372566082069787317899196)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9101173711791128519943355298382546513438723516597324837864999515127063641716559985046216081182074864891172873,30830500683885788332508126117271613,24015403004543193477223899436587072,36348603698803543262541502466758721,3169272794910591327533938546823,877108569188086326858592598543887985618277684290802119848149227661,116933333969616434252208668891460359412122296522900,343610791872621556206735088097146542266,1110983119115127993157147863544044469343034046753948850788592782477943476706145590877835739740383033268415,30343732754501496582094242084231360,29856974723800044570458016686971073,40242826342711010006213884897695938,271177440786321753299694849295800604867,244588336937369965121498335066463705300,25962752021863252519119547878775069,29856905399157844463046434238011688,354247699230681711719838945666519898409,5492981880016782069808270800883720050910052896136587483449,249914984595977341221968587545285794106,249914984595977341221968554559936960827,2069001871613459173593639282693170227157308,40242836263157024138059985339193734,25962722369331634455210688206870919,19180029382980763326010922409612572752151484808,24015403003334267657609265698478473,4922357907851473458932661787019,19447578403764350494485233679613207966105737613,2373964665282911193225364101751031268514191,571203542524741497279393761543634324220268749974924473114736221824468308955315848710466992190460107266449,69726994937104720170743664929120182696288650296211965140189270765934744723964658861457187128689662354,571203542524741497278968802728887700169004314343286718276190441009047683966243916185186181128442395859347,571203542524741497279393761522826497554795202781444805399458881468815237820573482218169499049243709643156,563979546506747594819853617140075564182289660034945695953201602362199159106521037826775028597972060282563008026220949,563979546506747595640139388528577564262052839632371506464221473463477468165245860280751847664168676508568666975082903,83575218564844444263564974433863494029659172968221716786042570635052581365612095242007774429076592910613382011289,1486422505706690099261426303436771876247962,16815703876996580739945405455302284090326227361,571203542524692605928920593018409715199307412605843334957314940577748135575347137169823322878653189167522,196735561092470088985931060166139615651,249914984625692740376979460881928395173,1110983392654980006476362327695519913090545385341557561536678668845640018007468421700169924708645982017958,249914984595977342550260259442916628906,40288013329350044785067,107069505615490646057029528997785546517995098511407721356564911,12132547385307178685761299984929150615064680881,249914984625692740376979460877364009394,571203542524741497279393754112132786366558696275454473623583464080742508186252670609550259104341695764915,3733735970368301969457898133941,2236792334497894310308399936385713377122913609416817658465477301909847063632182331117209229751,1393966067137469206136686692278718388672952,3248592836820578433420333685177,2221522815901806024761582831198841428777402,36347989615260735199092076455139772,297767842768886324675622598228019943869,250564832167677445103468593877522422206,19472895999458728325795448116255168,2941604261325332625176505391555,40242826342711010456573848172534212,289791500822561956476607513468725762501,22068687843956943137421666868926919,82523071487761766576879217220359240449046681129786396431451481685656879765438273114807768392976728460921416030666,107677697782156332955455546982673157297491663838976164132886988,555406625929409567760572181243700776638925,5665069926917310574834877057890852446125955541,47371563053654512605654,350926332983410195683655685715863607768,213350911039757357404988684168257968605,2941454345225658593522458630623,10005052861550576072360632763586792032583479489544934529505,29856945022911246148011396324301282,1104537541719606767881145787784713431365877260693379562,674825195138228473184565368710869585408450401883255745786822606718173424320440470962460431258039417180535766403619308,1685199085051895914015898220603048354278323534860921597487499572255216,69127888258815198368348548475975211506,374189365104777905589210038617256006048644514963364339,33103031854804450847416890883316212,36348603640773332763359257603643893,348932653486757012514218377358037031415,33103031852386599208192030580414969,1132574708316795968929658889488231364565499,25962722379003040868005932969007612,7716754817406511865505304920685925201629780479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 39889697489047750642887557724131140976249089807538696937855025387033302111232544027369242018768390960481641754904831547472814871891486799819793716963719166355320221602043487592220616532694211937620693377938673502829633045469617963929208916864676524971108145762544916075127320423398676502515632758466225915903884750773110054218452729710266527707418767006109954125680960642465885853500006420004810534773254972066514536643275412122091595415440768578089437000925100792708338917674065946441502154713216706481723264443339149930202974735578928466938677818004850806947731071842687434714661880959569721834551521689206205643112712710485529734309566659738255196266219705886642039237548412639489316032569877798843912768033990372930948792562099447766291792101184127284425962667805510580583214758320209379565831143870782470434201888240261547160061652876065632451810045330114385771930071000907617930604203582027557658331656606296073303715478478114322753593390444841367194234868451789355778309534319293728905769444426143942316466019262272752394880709368130242953721886647631289627994806583466388274497470342125292943798422414306799721209740165649057356839028737850168960272284501655311224026222094651050311361275002685410257731862658130991365334377030406013205192042596043574027441375265584748992197011508794984112161398621488870857186344049049949712944887524467968338958405892285689299299529713775948371812052682870788837041834760394305817425121404367764366814082603474555570553914178094680535721143712272208462081698369491028851840052144869359382835783976750754245243812547927948108432970981752561912242040969110055144854135361051503534147035342329532012142199196405250149993912729398050697146858839483956151472310524674565482046107207855631465735269775535560958074051718766031753636157796013042972413541374151447827110282756375054128964840368063248433058168704795848372754699758642522338244905628888208197800625417714407516535449422912655605453732720045904911816740024743990328378022289772695910358403599893331608125856787244735951361509454620873784503220994357369950592219698588714640643335813196521223385739504409223431460245704619055426011084584280352991358173839562237420003654043272274616337758510103468210959331900237600270802767025914327559085171364587050342775231700121399149440419298477576886629251894940178708393249908020151149144004021164556083184431300934167052818240819651963915577472294350634449618140747303256271385007786375707302427200597989832106677382457412847773067539748877115791681045311919786760092609653507672796142018930367503095585495495502403316109723401759095386023432245070339782021897107154547562647629731302802695523139761732156781745031390822123333370760759169744175000390011843581750012153226262766898403579370045140258866823895257331449091298729253400079531639026802246936246809003135159736197502554080062301054705553760831173647850308240961575791674336562649602024180909903800921046413260168304338779668896860579886560223125973447922256465960174938897237784870184921945748374169216795012823533068522384178511640311625185413962472374514180063212048505265671960929534762821273927410292051384175641656719668192263742053727629198260154737480728830902985709777396634038398717645961332218783931509784518047031851749341)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [898207368608236588677795696262892601497812394456717443144155415398562220390025794528946634641925021473284,26123742508572972947974,3327632183265444960345915179230234863683627539169052461211502090892988079145064970,10220401036394283348332306452693387316633833202525265748748496925807177860978989265111827524718416010342930958,35421207493800379324944,135618056532608397602131600385079783169813796098188599376847885791548492084574068951393441239544207890,30830500683886526202271074499336723,3733681566197788195914233518619,28559851261625537006045940329486877,4922357907851473454532463893022,30507200271690417996972085445171743,25111423198109535113332885581654124277511383157483258131880491,17363644247759757676430328708733485,35421459800942292015666,330047521977629370054974006,8438462922218652144573797151906359,16588313339014437755453873584295827326198700861025450026981161983723225298342788968538886155377209,3169277632975053034082530236986,3169281252668854067275066939963,135618056532608397602190901311197406814073627527120182651327302740555147655412527131377781233347041852,2052698227172434172356616876867954600417853,1110983119115127993157147863572088086986327541392332581822096753596872557188774767065407474647902575499838,30507200268063640538033633747442240,29856964834787577992552119096744513,29856974723800044444341828588968514,670530014650486089182659975031827528799549276997917251,24015571384941308276095706829724229,25962752089563983933305315077921351,25962722379003040994113323095038536,2003779316210487748726800763223324309592652,153389468659236215868377784714038285538259651721551839333075484930591050857952938591789909726185232973,4549891071638355204385110300131858758770989647,107069505615490646057029528997785546528875578533956164713028177,413046755310814839438456815484394333870361783832884797891529513554,82376122453397030418037764735213565025051134598167968385552150571086682204396375428882376200658614962085423061587,2060145019929749903983484869204,1617136797513395282441248437478981676145237,181448059778648693757498328056246409814,16458891953820091007365321505732923084446472791,234620424716309014562779574406723246680,2009142084206554078047524597867788462299737,134831242885694185532614019599237824513960719784538,14604483842678171126063670352779870,1819055463013820884145562718783093477262600639399796881327251099779392993329254916771645442006315967179239893202166161061240681634400,26611719850481367213785215750380129,13470597561009150869015588264451101484585687654,249914984625687902164655582360477866599,1023782637246374174374468139226923248000974142375565930,36429317316824530308452022712277617,108158837879176643950506191402753393608966096919164,9927175895586732761291789882961453790475170691940134733567900279732733543534143228849521618484269063002495615,1393966067137429579963218947936612573813379,249914984625687902164817707545795009157,1005715116132549012789903234928272413916985320363905311389785837849066940230002296822135280046580319754889,571203542524761871617985712702411156376818102346175318295977013751453155252899648771508357051816379259530,233962301564917945138945061925138471563,271177440786321753299694869087009905292,2539987491078707055652059845659161644676542213854593849962657227095724283959469556451878232639612846467808588946495651014539967830669,223313615628783822847821059426886102889181643807741198613146345373133798450448430207703694,271180037271510610378578591142101392016,247185130976453582885959783032435755230267710246128858743033850068787312460494781567572625,8477342088241829068781233307552314709841054381834537744087800730760075761244134011602769352549995477993626258,159522208010750405368408703335570086547,249914984625692740376979460881928428180,20892646864586795759316194190902671780450075600534528195664536,196734181541972067974628985725641661083,3169277634155644667994081368734,285804709201811064316636008327815830175,14318020388172696730525442357800960131483146916,2786710348319884233646210279821644086187763503863193014557405366405667571881843386,3169243775968500065764688534207,571202721504577883666734074271391726110963129579284724995769367128952065743065555389221651254694207658690,289787362894078070596967764326000237251,204715715923878002532706965746575612614,676029001627744391798195045034438936132135246761572696504504492320157261140747392256506826760085173465228559935183560,24015403004543045903271312713063113,196739780002063761798353350045605305036,24015571418791378817272311907097293,1227449845708373803650911260825870692057666702437169171939986824865405267856379497978623052213450262551247,26611551490636024528170818059115216,26611719850481367339888204340009681,26611719848063515574542745813031635,25962752060549764190503218990455586,249914984625687902164637537175642807075,8511596061658230328028660815156667420921971044698176083296605217646823314786753681507401087425340,3248480404210452950499029424958,1125543344016223866223104161066974436410662247804083009,29856905399153564386058177745427267,24015571433296865213048790492388164,1017773673175377741706563406954774033830805179914656581,196734181541973276900448600354816367431,676029001627744391798195045038418068399039478385116950588340353155653403524049657410270890647470688508159040904338248,289786876145964189709578563828674337609,13070103765463135331502226614322835946057890073998031690571,22534706888836310128334158602317264712002898901569414709829898527540692676897353493944672427831103721439527930838060887182425576429427536,26611551472500956498200073198607186,2285681197929921970044143617686288703500529783060105483522748740395489129498050563742929886036,289791500535351403258168309819045747542,24015403000916268444427422236154711,244591987919657471765212051955220912984,40641473009621571032888588079564367647874733614913221836709971304481135454,58861759635148802806123765577677272310071588816921656580005631363255475045,285804709508816567281951479211538979686,2430953611362396511362986670682583159193576028837797529155672148739315208894389097,29856964820278696837386727805328235,112906711155229565046484294556570112137234322365296,249914984595977342550242176875223489394,159522937622851842856884676791266220917,15239647192565983764412089510448185053641257773422621113355709748597519109987080706991,3343285174035372734047396688170017973599207377732193032117180973587406,124843189801511395279695072044656530901542708915904037677017901421877643932031205454748663,9244551933682148928286625305112833610471177941378172263423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4348300503205325418265146520497745022193266027432568001526851018389572012201666950142880117352896040120133394779424868324684545937132059160364624811455238378775075969421651983467818895788432998262654825630864683029236653271947932951308177295568380164653779843796477498892671977106726940454568865118426511148288478133867560692245039434914046962496373796747194394923499016890165359379788720478937527187197790853337772582323982520471464295093641651594000667185353473946242494014716950804056920014515803545359236583379145746782677476068782099341958474812313905028028065740862226659054156466262030090009459076786219969127998803394169143266313271585479760609222488126159586030559623764259251034777324284542648890691421656020432158028093097811707278609253553355287908009310820257293324612527313255658095278501736448995423998074084338350574670928362860204606641795642506665077525009870175742274872834101952419559316840880171831654271567494240224685376932447457454697391785598573259751126194736879522402121111607473925421200976648472351656912438231799351813701151718512954488226469452426112487366364359448562720279815413434991640382836529549821563276636292828216648405712617847503701272851545798948840223093142287276099370106705240621610128834234036395791361523435571718380536686068516621547688474290685754318665648232076519598320987698447447982078569883894915670007109517124104914425596677480155695758680148627278975728036935385712956497430389436075045831613149844595052441130511068192829441311862174704334279914467561073632545459614071026222722750507017031150185673135218615298557393863491581648489796040343711984843500119058973047471711331473790566212458356248443763199971078343115072728479823391442672645180933796432846412047780551570355410683280970806490761223035274023539559492098530163796974239094092352811589619451832391230492664198978138302161965898377523677510581051744552525361842064872504009801828512384807982473331282348536034680208012703297945098498472267896938254425259362174505326123370606828780247157770232113623111110103583091354567256828607567412580469983677559527972950107597352290725128819588305261314492423663896643071035118466323959437188761590984363668271394416413978389858466252814302877775012262336742908187607041243118400880263694087563165941801262040095410274312628108512291181853731022802605479655683939645712090925006264744078174579961081367605927193722281936397531153207075741663679478253483723563744504920559015724009264006731046681770441215844980280395742865283108058152215908045182211033614565292996988910126186696129873837482836349532792648895711053323824595362363845119898693381538028010477417886733992752919712259912467946016195355878746790277100029722442028250990246890667350910374174880568529063866494512994552483126604688113365345302490863440026485009545657410536680403371852381796320211013064296437292312337527201710035428331522870251865825912911362991237969528576121493517667377196142698339537036734531092959446730379333417330017024934927006563619217010437702402111395978969711925913988494149907007020267100446431115719689692188598001433414879745213242242301486392400604367146465824827076788535099355559559186842456790558819764053267601464409576343082868132684819395097841055152891770593278040773063841819093069496032853083601668520708471039284889949972232506037103481444864714868388051366272112670516900521671417545906754)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [227088439353813365013948138892033538196737641623874873734460233667550524841047,24345959506971931508774544288018817616684875009876990553051884226418606625135905578073,134831242885694185532614019599237824513959914478682,26611551472499923282298785941789796,149835186243697974078428481045505702277381476676134452207605116127740321123758189224152803841927126124,13248009304999474515486305502146518804101110902,2177973983284185192088931905767614252424319,3248500954916242623680628399234,24096463359421587035885299504323716,25962682735907564281258820534017157,249914984625687902017081598982059957383,7282936678689514770236921152335677202359260098274789530779,197398795817199367060891443150150802628,1110994602314944519411624819134510900911566876728764708441353207825204282587859566940537362032295420206557,135619458290398500904717079581608654471777577168078440965663113481811516131230821690253625603714555376,2750689403353888054776911053171239529168918742998094815950132431294824687915203031703644823918473468514395193860681021757219783417343]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 587717186974438836792475953254476659809337266463730828741849911622293692949748432648310955988854355497471245308378911286429259563618287801275332202383061683536261836282981310156329963406635885923453667414245292907670495888070085149769536579624172234344820429076690707119119214380503788381321059294159801559846341173612173506052188692717988030955665893190360252068704896607304496867216696901808759240465135257854071835596628331802438008215294127849214888247568502103538822405515290840298841458156249570282681210853035911983554096802234121837748962443116473936610300822598434864474532416531374599820738185071188567551718456440527594165968597799277964909094308743120376370900593447753931327555460789989778168720305376078158705721374041445977187875328357260508442279721443260901641060059687485469011128874219711754495122609009762613483401581547282398047844478939684658401562740199881297200295764618634230258422770566198269241522012520855271087832156770278043603272663946425039800315445915226497169626651793062814630690933550370288231264921525428315822788987825367077256606821969073067278712037258304170566735205195911184591519873158271281838220348069777299638792703379204089909109907744286854778157517114447787514511994407891257776676990066219593750762902919452116003121730216529977408030292989383915826125616608813714216131134182305163884968880007854665170628380230996854351665912106122263739221982559351066567369720359471290864432781161193079977778213112962272029176809082000962616813315166716501012053063507008139305389619959990927797629518831732677759941898340143936971127294030938338570577738124056910275209207479565061601427412427754916188593358739135985953184398403401844513618234794312696623342065045894953199456877780131909640925945041398553528317984497824745399512585536288970446528987218349208187833689591841028609182257368833980076785119001143719035879960958982881611282859176141706292350308932955715691690279296663824911345632870374717453532450658368161294602455742915519730715703873659083237915719725805251475005084871899367945862249605250545420253451016173429489975363515485173602097164080641740005699060123627052760550798347866117726057243177258781233461802143052543463948708469676481381542747350902667912982192346436407675916183503694240899197990989586703921551988720428654117296397635920994348702150813385821340082841228952181946007299104328145086939039891488497641113350143688359414312603483166172439084666924398122728938632579376653814994361752982236871385665374895289707236472477883214125225202935579158801368468659715665710127032706546970785240076412302810348898698916666798873653351868591819869115549484124568780386165226214749631683330106435338069866211634912853244589249116934348217737738738178221290739042386242461935908226902476444223600951301399489957231201606536772975460360913059962389937184096507351412436961881538)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [249914984595977341221752381781044895293,1110983119115127993156661966588578364542805928135662065504742625600427193439753266584996079594370704186950,69726994937097757645137462171415399542966878127246147794435785779536693906534114645621379947340865187,353595011656118440685056017081438379684,84329412658685597947591548682821758441129352306717631747922777473820010404668081920477266648301997773559569686184,153389468659236215868377784714038285538259651721551840063826303596042509959795354949931419554151505577,26611640622318853075550610796060330,4679299420362381972512490210166660735434626380745936770160652750748917734301461616738023422556409528078933678,4679299420362381972512490210166660735434626380745936549466328357607187376174639494294221407316820564052647599,4679299420362381972512490210166660735434626380745936426860691104612078308601452814065417368302886993600290480,571203542524704830628966090108234953055984665618400457698526410840721115255663582246248562543090286567089,4679299420362381972512490210166660735434626380745936549466328357607187370857484082621606061065492271619743410,69726994937097757645137462171415399542966878127246152909780833755361780193187683548258503433081953972,69726994937097757645137462171415399542966878127246152909780833755361780193187683548258518828929097397,571203542524704830628966090108234953055984665618400457698526410840721115012304382399517366898606578179766,48102831394628466889149075112455788981389413268466348300626752347793624980336435330250654011129683494330236509880,334955385490204681937490663171022402627934225054925144848856683351790019615031132217613076205543232232171750492839609,69726994937097757645137462171415399542966878127246147794435785779536856225234484186870270314743439034,571203542524704830628966090108234953055984665618400457698526410840721115985909560976368962459070604877499,571203542524704830628966090108234953055984665618400457698526410840721115174553755708416609397365874466492,8511596061657441118791194112721606389522323990142352025687962131291100327969022979440839061774013,4679299420362381972512490210166660735434626380745936549466328357607187375510025496401763470864917033912475326,571203542524704830628966090108234953055984665618400457698526410840721114606626474929395108976777440108223,4679299420362381972512490210166660735434626380745936549466328357607187382156814512433659984147573207187168960,571203542524704830628966090108234953055984665618400457698526410840721114363197939558065484140187540889281,571203542524704830628966090108234953055984665618400457698526410840721115255663582246248562543092702486213,571203542524704830628966090108234953055984665618400457698526410840721115174533943831346732942124344516294,4679299420362381972512490210166660735434626380745936549466328357607187376174396065747969745189349318964911815,69726994937097757645137462171415399542966878127246147794435785779536937275637481395952146057458196168,55318746837149797291027601346040529119555467654245686012975369825880007627765814871883786674883983092700973997769,571203542524704830628966090108234953055984665618400484636924590123923703504872592334945227695514506600138,69726994937097757645137462171415399542966878127246147794435785779536856165810943858984756131919929035,5376638963954050277479559856028211222328148686299145558222659503524850248380747623687778163334954740795983503413213241036,6752631129017295235012885681859452188658143312777038028768098467745241206456918858028918194123907258105568973,69726994937097757645137462171415399542966878127246147794435807559603641611304807901680626143072460495,4679299420362381972512490210166660735434626380745936549466328357607187384815189404080474211960785040765460176,31072858659511761202855011885897686452183784859987290610035176768730756570808970166873617374657885346324220106644498084372177,571203542524704830628966090108234953055984665618400454705371057587031938774536856720075504688424552603346,571203542524704830628966090108234953055984665618400448719060351079653585812253685434494539219924049567443,4679299420362381972512490210166660735434626380745936549466328357607187384815270533718888818642480829770604244,4679299420362381972512490210166660735434626380745936549466328357607187376174558364655806800635124775047503573,571203542524704830628966090108234953055984665618400484636924590123923702693516776184594102438333757103830,249129521306577889759580455674021190431776304771306176789548617059373974865003838185271685288400764789151536935085353395510419159,571203542524704830628966090108234953055984665618400457698526410840721115174553755708416447263381242617560,249914984556359634515380985599364964058,69726994937097757645137462171415399542966878127246152909780833755361780193187683548258503432813518559,249914984625687903935542982650268786401,29856945013238511299404872841338621,249914984625692740376853333698713788158,2923872924840597328651607569360796778831680,656327998529547153012641583987818752725604087683001166777034795476164685395525188761083290756811445876430834730377030,249914984556359633187377541878862585709,8511596061657441118791194112721606392133745437622176787343788465307921889640686813185341103644539,29856905399158139610951618959679356,11585384216542928576206676531132171207055025445902400488642560366858492894887966122022824016749299604038372257160854656079581294912184192,30587111768642706157157313835999135,7339766774710753541985256013278338633259249716572760418841482135596010902217462753938048407919431243899445157,8238818232178861574536699989739260467996707968492643756620317035194310474724809777907302913042796199024893900,69726994937097757645137462171415399542966878127246152909780833755361780222898244491107630029855629262,8238818232178861574536700050447663350050741457764097399931207145937746731925047675227375154900947470265720792,67492398958009234018604646813267258163615674022003485900236448939522021227929990555462657268948669786997567627244,67492398958009234018604636866802529967882830725629022864637675243644926259339010331801064493616143224278534430717,2444838438945281434724933287885962894155775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7878001224956661009448719222648414748826199820678711311054114930923442402923092570964293237392916832330463819591057844818081468184806273903604643600718338720175616120444200201425989978817751109669659490384293103423950880529496783230111034199738399195148028250295275828598499740244526872141769107440212675242976370625107405880344893994797872886728183534287154335148380181587513338815094472518295622582678108906745004822417696685517844385219940345745977654295960742419648436802289558664241633123096853768584238858321629202501892745443968551399744137534751820830991246861310239362002709070266221974404899554214797556913986101346386869072406814095943873370604660225241652148901953852988297748241847714092488356348530043273810111338725348951145726371615151970079200363245674034886406596168055529697107273743485240330696411768741434864220057315784540811276394530158497074831643693779005722235526107564263033992433230080071691108654234975193102565389443332031515686138910793583357469141754820060776150103505588342746949454831892690655225274904424900509326620871178150747541277857028168991531783048257263910677917156146827553215258701830575770848460892744228357668522458340690142180824245812874872041316873566428130972823635850186927890576178544888154420799398804703514784395861960602730986373965984018706004784534745556055004334062278870024114177231044004856697702425527520145449744985639408895364042366378251005873761300679636588297441768535492758545080357434029348603242138530368229962326239320888280374884875310727786852493653836786153503150196611688128496560551454793521505429640694120981882721321278687667010073226628654957352298625892777900080187854207257145679134746904025320768866124624144560369100059346598761815462325775283038278835838834038345366501853121999385538348102690598863617866622547690492784165644950333821515455960674183775137135147839701956946121121969928726499619542879272804046720489510568952518357078684860321607224772231607308975608864374129746482446180470568134583073512125304751877878013904350976156311174981898978211388259769662314563614673325399126647481446245307321863411873001993646617101252733486275974665140220772449865426381576670813797550584770912497555102307572073855346051077509005528812520310726431395809446824299431554440168248800939570479023699885912903508125989840124273094255625309887020448494229614503079194933900174000663286152040114436429155122101718456070184393163461447501662497694059119732643160397943721980756603281463466664416999369563205980827419993675195161017922523481040724137172588792890756353326359394603685428182937196068358743367198668190338073590611177140077260136324211537297919483093151913346406003314988659222621285183419768378435188186646998908776398367724390175817643255323370579401556205011917179613553435169411944060898386623634185090348828256141424462237032927286875787995819908532659637064599628587907887974660932696787941243812820759699493935983242027112774134321517218011167367517847536907768496719320928701142520611701210122478234915604814542002336396930370485153189945985010489148643243645620864375222802)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8511596061657441118791194112721606392133745437622176787343788465307921899312683918134104085864660,571203542524704830628966090108234953055984665618400457698526410840721115255663582244625086924022144409814,249914984625687902164817711947063206111,271179793575574144163236001569347215589,30507200268063640285884836541604257,8511596061657441118791194112721606389522323990142352025687962131291219170212794375947229377700270,26611551472500956390102677898502576,253238054615155030059238978532629291441,2971918885128409608004705113283545610758382146276204648482288392820678944891183538,7339766774710753541985257955947230858988320645908699069690845865418778910619449118158083013499708337098432947,40888108580347251213072590719118945633292752081900042095807685637958279794559828504299321403710837502065382629812,895967623866058788943329862592348235753882021236895706308747374304794499275840447977182472709302864945589,4991224191936920314095775234267449418126556650622563732398399125727329076484354065466225757288920591097766326,895967623866058781980622301666706680303087585864903219571506078507107091763433941270969150353695261696439,895967623866058781980622301666706680303087585864903219571506078507107091763433941270969150353695261696440,1747805223165612392653747998189517231202745,334955385490204681937490663171022402627934225054925144848856560746154228077034117101386642307960202782505998045258170,60127369418430493015943233175301936749020079768759405617547287885108849632118184063268765691053867827642968940987,60127369418430493015943233175301936749020079768762697430130952426688297341464344934860032423886631878766083809724,334955385490204681937490663171022402627934225054925144848856560746154228077034117101386642301914245446801951046083005,60127369418430493015943217260776150083659773759058705103353214159916917311262040158861878558692820843958978585022,40888108580347251213072590719118945633292752081900042095807685637958235193069431605351940123077164292981678776767,895967623866058781980622257203449038870835075990391624555729837131536651912657667025815153690115301286337,40888108580347251213072590719118945633292752081900042095807685637958235193069431605351940123815196198710785712578,40888108580347251213072590719118945633292752081900042095807685637958101372248071297161831423311377570196030071235,3248500958310695756813893378500,60127369418430493015943233175301936749020079768762697430130952426688297341464344934860032423886631878766083809733,30507200268063640159731261826703814,40888108580347251213072590719118945633292752081900042095807700604466555128787980007032846216496976590841277686215,690804753951392322323385886684872962573307206735595201037452937568074819545473513496019633973072473992154559851635144,1508504949279426648229915461812111670426019511821934055500180924818821439431526802742143759103748289513209219807095492025535845999050,3793073566834931787457887193102744928245090925291086000007421621695900181037542088248263554773298028647074184143055200715,3644646608061215557779493003726,2743954517935756754431923512697015522328037171649946786601835757945769267841933016843840329830880061528970370084405092815,360820133009093262320538045158056807082499959126966590300191804919389319660492633647929778477052806785804827386231880925998850512,60127369418430493015943233175301936749020079768759405416680032352735065189372922520623440375778493604793864528338,2743954517935756754431923512697015522328037171649946786601833950017863840686335035121369570591572285757207824043375436247,1829385139413300181873522381351727556241097400082225953734249819023756729083656406851989381610,571203542524704830628966090108234953055984665618400457698526410840721115255762622285537393281367676133867,999834466600109036274167881748483986135981596124226028,10293792991284945554592073010550898212592046419363856135576446352707923617582334789411994191668101785258664429,388075961733464935182213617,719027789234012249346584109524642028676591171490449746852517903559143338018636709769902558533300340761086,249914984625692740376979467482219422207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2812836966718223744645605783845719336631417846803763307900496089526195074392333954739640230933669056901897460780460901261518292977889692887125933625159212751069410877420772990670214408755213769269621779424357944182984695260726295844468912709272923113080046484851654886581847819656049794718441457908938949755894535033466032958593280901860207022841942919273585543827196538567817689881312657649231515496601280234828568015016318750074491049742096259573010234023858960660024545882806636811910086697946464300066123985989752902316559764409634487522242098659665612580239944981952900371076526036045316193960132678810920597600872707187759961463251420303865692915934614661216647685238265316592526681230501149514986040738292507471412239873653436423618298798869122600166002127143112667411774970216867991769987846938173023910599083061374152307140710609738960837973858011510748839331964417672822411415673539320231198287886350649343169484030232721410826161780310166922740090026643865418785338633926431405626522154814708678832552181219784222220076402291587591398213591970274289223809501861714839182172740529926923137161403971222244659166307736086390340232903653496674123447054322493816782558068355535809834603348033374967658852319993423449713741995732775681413062338285058203080916685031758185397226395586020885014068707497734567508224036044423839039781528051653863290604856886534684297091596228653342476668451690179158166577548546063307530933108979556029442850034173429638420061775660317398776889684373310291553377008784877954233770395449815384042184943385481550326979251630428643807048929141791720321225060916342353563998278922285225279958326490130227849079197706278343896352328021889118778501883496679795593225383071010517607874407522815004895874722762126991024169284398050801549668638882652847554863641322308057527798619679993409924907753193199553556476993655709728455633213932061816348636423533034183473678116761435641699728356674741206133590887906494501658892040990479384998477998979813529136819718209786362887094487514717632476189657596504965967811093673708318838456533119499919120024124779409689869336458167221566285916617502191168397274087366807201876074857484805237628784113706131968878054508385425907939657986313947698742666146554139792018925147072445148040793138920703971754592489410510726219681235452690862687622810270405591985572515587120032677287417042746767265797895927258990405677786317525447652723475336787085340100814994476590708495946275768751293415606599663863187313228108252553883142137295713221741612398953891703802986421578139310112165621272857187227721699046976973306839439539436344244879209663750626295497371706010799112297723934946655465050755148487954421357096831284617217355861109569180286421048462866539884893648486319812680433926840565797345385772023068427022048226373749445663010970164623359213794208194231409162500830927853124685186563336876377574932556545980245721304883158306237404182550328154628653521848892981570555250631972432156358014959604)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [573444380992454975660350509528709347958362442795477164234621280735184585549135061407656003343736367063596,4697656369090191160609591374059190597309152870038864517532317676363388496299114860803361887928070858409615917,571203542524704830630180436046047800350245901487270737200820266921639016787851511740086180268990233944622,571203542524704830630180428635354199589950943027748295600887960744767237404598967940985686362937517777455,571203542524704830630180465691536632622633076900703443342159596631473345675180411287087356020324466532912,4679299420362381972522438496354467688301433767120915576058967579607884284663552649472320410622067016112120369,571203542524704830630180465691536301163560549692445211284353431763350850386017504476636872139333804597810,573444380992454975660350509520566501801258731404334305644641375886871130721220864628702097284088666890803,573444380992454975660350509520566833260331258612592537702447540754993626010383771439152581165079328825908,571203542524761869131369538073220232989232258662982237939579647792193687428864907265686817171067841389109,9101173711791128519943355480633752331327875766974928527280795922959824308590695441465970836065337138890252854,64636571177356253280750430202898391520739963457804770366896144869132715879929244251665111613428178486827675656759,69726994937097757645285695044766602117484112264024710244166040140411699099662611197459006557245252152,571203542524761869131369538077742698907415630652591885804918740598268610898405163441368833444051463283257,571203542524704830630180428635354089162009394378727696644794164312359998186855413214800803762549936988730,4679299420362381972522438314236671545101915937994023847691266868733412609887583928847245399501046842063430203,573444380992454975660350509522376636794372067411188829123677271477237165609502178883193518917140875420220,4679299420362682345712296674960016090884046692204795060667779459914842576535994388031807469210596703591309885,571203542524704830628966090108234953055984665618400457698526410840721114525496836514493279375809619010116,42269779694300111129762071652246087,28559851261625537006045940597924429,4679299420362381972512490210166660735434626380745936549466328357607187376174558364655805472307399890873459307,233962301564951795799764034488533230191,29856905399157844589162622336017028,100895451276678082452800456419913007083304462323939565982788788951342109649129953189586432314533061257,69726994937097757645137462171415399542966878127246147794435807559603641641015368844529752740651442828,348265605361961126402360251552511632049,38332820851608633118822319801685284744680790621858599251298585030905128883908522639706111094782384254255705989810,4679299420362381972512490210166660735434626380745936549466328358142443385858778041201354738121155371073643188,4679299420362381972512490210166660735434626380745936549466328358142443385858778021394314109555070972687655605,38332820851608633118822319801685284744680790621858599251298585030905128883908522639785342884664565375682065048246,4679299420362381972512490210166660735434626380745936549466328358142421605793209698740034824179397382086173367,38332820851608633118822319801685284744680790621858599251298585030905128883907193006062134105876071968250399924920,571203542524704830628966090108234953055984665618400442732017957105972572580498637802340191675033581626041,4679299420362381972512490210166660735434666823957348541418284305530411240711327271246610178901574564729430714,9853441257835871918710715532307873732615099178132554108019413671963326634955214193010175755776340918280495803,9706657346412507341967622995008540168404119018825784116100207986242563570885551165293694568377292874340999868,9780049302124189630339169263658206950509609098479169112059810829102945102920382679151935162076816896310747837,9486481479277460476852984189059539822087648779865629128221399457661418974781056623718972787278720808431755966,4679299420362381972512490210166660735434666823957348541433250813984145989254408114098524209620456236208202431,38332820851608633118822319801685284744680459311070711811518176763408088322257451306916984611286563543731818046144,314022468416377922509392443815405852628424132148568478534463937320088860984027061349051902907163297380338076127175361,184143670566336260770253352271986287893801209939200934509299429299172538993106299162502473779516652983118146204157029656905753282,38332820851608633118822319801685284744680790621858599251298585030905128883906528473263208332114199839736430961347,571203542524704830628966090108234953055984665618400457698526410900614801140606178260500764285905567589060,4679299420362381972512490210166660735434626380745936549466328358008638914667594302352140428485265202037760709,1193853674575706741984761873005152215638380016904195448249488626599480603383835776263663960214455992820422,38332820851608633118822319801685284744680459311070712213228161909903119246187160588075567651156606976832619782855,4679299420362381972512490210166660735434626380745936549466328358142437941340907286378898695561352064396272328,8511596061657441118791194112721606389522323990142352025687962131291219170212794466039013402845897,79967857157703836125153547849693513768822674051611220894759129210078698369267634380343647544107577370706995946186,571203542524704830628966090108234953055989602533856023122349158389942778407075105558502113729002592117451,38332820851608633118822319801685284744680790621858599251641870026042811939575713810640982812758891132378501194444,4679299420362381972512490210166660735434666823957348541418284305530411240711002752692951752174791408708854477,8511596061657441118791194112721606389522323990142352025687962131291219170212794375962622808924878,6752631129017295235012885681859452188658143312777038028768098467745246650974789593046752050304887156478419663,69726994937097757645137462171415399542966878127246147794435845673222822218233495943301794052092043984,69726994937097757645137462171415399542966878127246147794435785779537667551326772754349093814708314833,314022468416377922509392443815405852628422322676291267868746873045179934742538088409415869147250876743101194101170898,69726994937097757645137462171415399542966878127246147794435785779537667521616211811499967217129333459,656327998529547153012641583987818752725604087683001166775226990176373321335437034238102933864400792968878429562839764,571203542524704830628966090108234953055984665618400442732017957105972571931431815087512354873909581030101,646477496980448533209571823962782849274334153086267651446629334496314266955214668695503299421233945040828878695801558,571203542524704830628966090108234953055984665618400442732017957105972572499368999387733509979244576482007,314022468416377922509392443815405852628422322676291271159755987687592018651068487127054737557628626685382892858745560,21073691125899001374285356234635712468844896910273427766784571231293007436975727772780638545430561568481794125818960409633497,2572472061266967941196942899735804744732035667364178052897508635225362987549686392491222245964395961772698734032184255194,4679299420362381972512490210166660735434626380745936426860691104612127318568102492839681605658017385018401499,1508504949279426659312181560605785751136371545501773904946121132906248195346336222759035784148612834748527120462749291831534089773788,2572472061266967941196942899735804744732035667364178093342366957943513575718363472742514179568922857883656635732566581981,4679299420362381972512490210166660735434626380745936524946399704288221654119311019099586372471253971150938846,571203542524704830628966090108234953055984665618400454705371057646926289273457533315489591934085859746527,56520008011289885177904973571348772887503859483310555305127110630055690107671187638096267722895008746224679494369,8511596061657441118791194112721606389522323990142352025687962131291219190765123857427654663840482,4679299420362381972512490210166660735434626380745936549466328358142443387852863453504533310371079925820138211,4679299420362381972512490210166660735434626380745936549466328358097841895461716775111242673009774249675694820,4679299420362381972512490210166660735434626380745936475906542396579778184658120490393668297869676176644088549,69726994937097757645137462171415399542966878127246147794435785779537667590940854011571354395505435366,8511596061657441118791194112721606389522323990142352025687962131291219170212794375947229377700583,334955385490204681937490663171022402627934225054925144848856904046114412578360963970195144783794969782850847598813928,4679299420362381972512490210166660735434666823957348541418284305530411240711246141609404498039493404898992873,1191613929833528937774204430724583771360258371406960798715684897656226044163237718505241161380481126736618,9633265390700825053596076726358873386298628939172399120140605143382182038850719651435453974803878439372825323,44045426392711579873112554340583106333312983291866038855003882436448891560118729693241912014396324115814663761690339592741612,571203542524704830628966090108234953055984665618400442732018135528273032485684964208599083740135115825901,38332820851608633118822319801685284744680459311070714021131547405481815151787808188414226560236305323370492306158,1414231471745962960962729068741720118048709160876757872148750044782530870958003623127212105848748487534630980714305360812575272575727,4679299420362381972512490210166660735434666823957348541418284305530411240711002683365891110042283615189050096,4679299420362381972512490210166660735434626380745936549466328358142443385858778021394314109555070972419220209,12316339267172617486914118215321411997473689248527779050557172507664840467427512597402795945075442,4679299420362381972524426757086788361785621728535647276286364540386876128753001364963041390704035763943744243,4679299420362381972512490210166660735434626380745936549466328357607187376174639494294220078989095679341732596,571203542524704830628966090108234953055984665618400457698526410840721115255693297643337411985972788306677,40990393042805062811265376880605119526982536716651135130520669431225359507093503363335635035499661051899551607192876214231798,826535536858546851453341338991927354026430155357712924531005759089394562245702287090034902647253149786871,6770979117945215807105772249021868884184691082217149884418769892057923432214290676775466465002206785555243769,38332820851608633118822319801685284744680459311070712213228161909903119246187160588075567651156606957041410482938,4679299420362381972512490210166660735434626380745936549478301710707668441523008560556096410195941139786343215,13384332785133072528111631166712325360367972622022229262085165932639483690154466480702768881443677,493794722969419926261990543577710588754964585263951345748779022575863199714403018064618170035876611397854521962111855,571203542524761869131369538074125079542281888737770084172147614937111837619552333624614844746904824292239,7358114763638674114078143005399575503163856491889670746291067564092875459407680258787654583098772597902517235,4679299420362381972512490210166660735434626380745936549466328358142481500142572596504899144779015813999993844,60277676143728018809775326528418800920437204098858621719912688883242357634934694945973313334103535709924106544125,55467860934207207891810486263987149899239553701399628003393544236455397320184415130116204662434902640913396376575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 60066918334694197168737299784905691181420971699907456474252272904516186303441432583893108124855252340642627426218705848578756937866324273377636781218604034450783196775657408029975711366235918667412756493789097239488983479314942163005067387672908730580759903799068177658220537917414975426528751134872600143523762218995666353466957956833756159478314951723137130700212959549760400549193760960346763116212405594097004064010265657718231187584907340376787715823429312633015917200492998163703485707990654678159484317403225886067111359712816556740879865642584857255003748567140936727843787238440216128089104849826773101502938099537440190743509851775271878908523371049491107537081191408328604910856850204303659294240433134290288474421751052456001800923129280383707963343029472049463688476125766587994263680806718180001872004695659558360326752543171119325177938325428280650925335577709773228174406717223388419194934330378603880841121719522273874639244746481827990285678089258852805716403061361906783845079764416211771959865796537420409265579403169901200015685719465402970779054333895460366434981790837088415941943049166928520414082123880805149587970928822275354774881812814521507988386522556028177734387869253074534732568337593919010938316235972196929340147563648984849413753210997570580866383178967431829258153564016566366041009845847010392980360799242166059124858061811539758960697018729535871741959743517758672058362367392671363025870927588551717602553880112350977197768503669384707662628017589888816314287710243510867826818384842729184668156301604880200536119710772085096059945627527810067458829425891016821736909631563639315877531925723054363711507077640896106505101086530296376737084357670755738914493588301032534747124861625485182340307998076395226358335041293204564193771284803013551374691013510750955256691025608121361837469617944445813089281589695429380797272996143259806457530613508056023385054594928880558050533113357878247944230644983321465881991365813082932933627387598377720637403864083041794042944792393280859321275471831520686246594258552102989870489727419063684646764261347931776772875283756743875889627763035980600891441030927854138609508306416388154273267930385554768972008933715018265094802553913134598558472324724603764897067548639103480284613780726073426570794751448681031619832161546611087380940163052792804876182072580229053610443613131434650036913769097506156392452346287798971321827911464751089573184020942748265447465977162174010298964749875310675850063750230635871839563153204225411267885097756844643235298658254790004355768533153049869519115991636891064591441045966376099448596681212801136458948559320474540121789151930308814939087132766258401949580682241556762769757019206397386223877104509297532625640308221607591821590404558220392878245610374982411593966133828450347231970730899754639832984666227167048543971985546741743016829504961899976700339517671291335733717931508952547642465199135695359090518931259225526179166601559222000302212884790902266692894643810244489777104507934844546134160142714941095828137574487427277622214961781735220403450143112088640580374828999923469836337847490629490042077741131437661155618236610400655212426848751794294821926231413867954578300067505529453834426158354687860600599417187406584671774299780390398564945234760)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [571203542524704830628966090108234953055984665618400457698526410906059319011341193675914758004813590537380,1547524900670038001973731549825410442418027230427981126,3644646609242095424266218808662,1247607548387974041544471002526047814645859111417244431547329523883898562220453897403033241526491290903896,571203542524704830628966090108234953055984665618400457698526410840721115174553755708416447247985395475802,69726994937104720352950383065578533861139158716952845964414988036401452363343585133921742857280005467,8511596061657441118791194112721606389522323990142352025687962131291219170212794375947226156475754,4679299420362381972512490210166660735434626380745936426860691104612127318568102383892493749093645753268675948,4679299420362849231924180166447737443218972465122334289187145284354938565155904671472067841109904647822353775,19535204946916181257433791119123231822078311575335299537147240499914492183378389060851140785664337059082515400526998853647445170615068020,555406625929409564133794722399813252523418,4679299420362381972529897494908848202606516706416927440639013884298589184207910598071332403789030025433556401,571203542524704830631090980552648439312680570199473730561579380625707136297732334023643547306140123637170,4679299420362381972529897494908848202606516709708740024303555463746298530368782189338065236553081148548425139,38332820851608633118822319801685284756441255968848171296066810065593019307826904365379135392462499945613128476084,69726994937104720352950364970524505223822343035892348751733919277750803776069824831475400660018636213,38332820851608633118964920278293284475752584926373918279820686051010200191310509705513147052539305340088336098742,4679299420362381972512490210166660736870270504009786535179372033860419592876223216774052614923008461353625015,4679299420362381972529897494908848202606516714645253696267173590211206078040833704286272833453820736715204024,21073691125899001374285356234635712475310402525615064384769648982842771638972632504173374163634125088261101251323715137938873,69726994937097757645389439328969054429386971043405611510438121590343291369563118618153045052415387066,69726994937097757645389439328969054429386971043405611510438121590343291369563118618153045052415387067,4679299420362381972512490210166660736870270504009786535164405525540483874327821535867959195110710601754715580,69726994937097757645344976071327622176877096531810595734196746019903440593288873464156381472454976957,4679299420362381972512490210166660736870270504009786535164405525540483874327821535867959933142616330861651390,4679299420362381972512490210166660736870270504009786535164405525406663052967513345759259429323987816106010047,172635677703375701524244431948216466949776497329688053380241051894203900075883825289707227960904263546301699745748756572147918272,571203542524704830631091002796490259107240809893047805844536984096692732081303123414192615458283788019138,314022468416377922509392443815405852724766768896804219258383693425742293441265827371382731425839856560703822331225539,4679299420362381972529897494908848202606516706416726573383481510514146438946367952746017128414807176329143748,38332820851608633118822319801685284744680790621858599251298585030905128883907193006062134105875981876466374780363,8511596061657441118821048196358745265688449160314064399849125288491398334603743721495069485802995,30173966183649118721532930008489374336612095527033409116807321455635319480751531075060,69726994937097757645137462171415399542966878127246147794435785779536856165810943858984771525351155189,38332820851608633118822319801685284756441255968848171296410110025777520634673773173881617273186835994512097125878,90618498937376261812239307704707312060826432677367,69726994937104720352950364970524505223821338552489127917247805413509128117114302738642314567652320763,135891462873206274092700410621031168302207230647482093258448709836965096326252087467000335643913070079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 86162670733496151287532019332339516451758521756121790074383899267538229437545110001539039989929943021632687964771525447405657340324466635574473609225632904627177324838811055986909844025161211512532262610656717691504011993215273561514393098325025421292256544678224945103523946718114599311542680694026296096969895411261559534628155727624513882455646347826846290574341010244307191253016790581045329142593138712239729266272993657488170459835131221095019990286768100259314258044013855412252775343671411637987818372734920146251735262415251455303244163765032788396743000056075568964679080200087132540945750340001840876178510582140796130505288909935219698138548796626205675927527303972778279097834202871503037838690600714538315066192535869181117938649032129121615448527955538860073620371378819925196478429755468058773335742938352121724405185372682749132069725102106885729838185453588055837111183662008556995368513325209233885721059548858228265044021285722241818709450159751984007921931314646674025148864061035231432660586113272477582227485636780229387195612468204605804673428008423651430151605139853402430099504521944047264709660219723106644146022735866124800251363229904599221032196168238919919423780964152265267431410514134541943834305435594104778366859550183199379972689107435475684829767546002011398716576919583268134632932254617504423945646406829683428157756182176823817703237912495786182819650330486831796501946874020832916984665127554429351810819215928379026541846020729614743057739055785886402416696305325521946075415017790804385395294328817664386568136375766959820391379565091333620622234181851962201644763682575763331307334849156076946745158407947983987947176850259431762931577573001969190891015121494570822445139757231623296248833597772089030511921818458643672321117393231323793785654904343513896445849548583857188417476610977836318775000375642615078487290715930407386893859130479536578358564285664250604844709915931439926571937047050384320497392167295316424665539683750002629669235019359872733051631107884413926224190703006323748898193433069122890073448012977929701791484368698342099995420228764446485227579707240477828235030336106994166850942580720680894880269145654791150613795862464166865034806136119243785541322423397859558391950901443355903610719480210446190607830264177696858703234456564258638609073162017026440510575718378917849854237064047805907506771514004080516026237634162581947193482115284575300695842770629128420137327367885990152652276289104048684431364555397196363663568712885811780736072840134681335990138430264242623627778940797746386204268330770654743536464765538695082047663241977168689236507699111238700716694788400932780278193862062896446158447941691136242355119334752702988270048762536138991397737428981156090308986327632040408157953441933910732647033650119767725751623913748231411382319254481514078197024246155634076098411393975783183413561036253959521636497196658896269363806406867821061666934512086436481254766366590678698375085080967700157591381369013148525076923713337)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [314022468416398081033993424969449220000952973381968176042457148817553709561214663903250435638140990129325500233000450,571203542524761867639096435065034393253701006658875087137154936100789773311954251984228053456490797835780,69726994937097757645152295319524005884799410687035578754383146713744904278019584719815909581902685701,69726994937097757645404258905704405926043913439117495840417960770643588318507106052925117014323865099,69726994937097757645152295319524005884799410687035578754383146713744904278019584719815909581902685709,571203542524761869131369389838536746793552634150030120974204266723334584533762080263501727085799541941774,4697656369090191217653563301072216789721591554268233168420669507278070331449237941824312171631822274037917403,573444380992454982623058174221251190069801456133075518616936493296960611305340544484975172468153553888988,4679299420362849268592320681764155909658200328873046425981859746857272348586048797068213988247468971093239518,69726994937104720656514657599274423400974735030922524534461672716008653389269059573226599954218329823,69726994937104720352950395731442573608084523376018892227619233560198202603327538798420997598586447584,571203542524761869131369538065982343813119725995647824538261506521205622009381691571845821287644704909025,80118163883001361451738474607888031338574717734741353366116575949264321452085697781798356039406717217421597452006,2572472061266967941196942899735804744732035667364178214668708978350677475888685078206691667587020424944326654337554163433,29856974738309073029344614770058986,30830530399284352993549892046989036,21073691125899001374285356234635712468844836187047346940660670119473336781060491881038337081352906482688008837946970627745521,69726994937097757645137462171415399542966878127246148525275921762653025601942644470162789853751781107,4679299420362381972512490210166660735434626380745936549466328357607187376174639494294220078989115470551033608,2572472061266967941196942899735804745521289370802620164156451291850912298617318109174754046467258642125678060628684678925,69726994937104720352950364971518424100921275955868902702084993526541373541419248259478955068743591696,571203542524704830631030286982914493885538066787578769493509092068092242899659142963964989948313724888849,4679299420362381972512490210166660735434626380745936426860691104612127317238468769633321259261779156993681171,1952132100338757036844727829963398290105061695176949009484386553432891787591814896112395091947646660690588757874132828908869759641399,21073691125899001374285356234635712468844836187047346940660670119473263212285564497969420805840636719654695614609659059611473,8511596061657441118797527928232415413493036303984174668566429822693901082255630475318073873246055,69726994937104720352950390301479656530033620944417697727750566058307390124511536630355858350063855465,573444380992454982623058174208587092877119289152746035868174031969952642038997436150268794819613540067178,94907467501929148043064141294562783614036114049271078276176312154130588370057315758046761345264061921612748486570841114474977919179289634683,2706435672496521305120557623985522532923774412386153439576321087587540024258053969475535387942942172193402498221574656478004073572220,21073691125901105723597724651237073545009560414949015274882740569718376764106561795535544328651035822525740012967160289798024,69726994937097757645137462171415399542966878127246148525275921762653025601940226027975528866086233994,676029001627744391798195045038418068399039478385116962107273988915160446177719425834809716177252298691663782553429899,686088350028150198035055637259448266729358,4679299420362381972512490210166660736870270504009786535179372033860419592876223107830492126275436055850231695,291097237868848163745310770260143754215215319027532630222249634562648716321265534473227572227483049915466784865742763919992268693,52912646604149277807126143062511741845749109366305347096222750764032170382622285727914710479950148873152033302503,249914984625687902164655582357793056746,4679299420362849231924178163070442335435868084361948596971540606213908495021228764175503860827545339034707952,173312929573676829829374484233321163025569192203164092569381497446939626538689226195973519721201032292820176985257266370163353599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3639488468147356120160738202592607279895880636572598917028001329929112064695304130874730035834240989323413352466559690777711747262029073104644882213004840006971588254312882233217804498601062584484912141510708595143261078101763247999243264207377633141837627866035039656664087556631716913883448195489641073904625551822372183213578307785119492240877460045353004367329757661162768910711088458063123491039960353243400965048551182954918499929502977388941728783598016065776516318585063469728176229275129845673812463236215345438784096321443138285993435235727880759251333945101779826678222038843088782617554996926856702361367484877091258625496278737982869161831024485970758625303417599893179009119308749164446739912739299703190072399241997963717210464776476546943216615120866197636227292908018495637331495605438239884314926389227307705130618378152645768477795670489346963966410661408830048397532198874995783927871700553606326847982416663783316555162562883892692417218981061342988149394575236447534212404689353726564319420463075352155227045436465385304794547122367132256749135635804909143389198603738704389657435862149481715084495273170475074770080176196119451085788671262809952018299887468217352499294368138183171098132778945851021283176717741420490775223284924994938292762851183175571944109762562559607598430992792456998365800020155723723396456938777175455277158699428140200355373640427938720283210142158416647388511297212600453066417307887263118304932579207463860361484433855257412243274156759089296032124471921379743937330384827224072591034956733652913157929239865519588993289766114422612106395341495967070127641833706015073533095438233509827823250806478780394266043848911555360338609463024711725007747587832710287109444486325602103532330612029499162318355117123707065270408818723804822045337990735900960706776236314416229918723086601338635952954075784163228441316074066358380315513297505449431554978290202381628026480019849418482796925080006180894700692521070361723018667707613750906201715403536603366017199356797022417972783303921972213115722709228728245534809918135094606055344531535709251630965293285954130284897854451764535352252204609976139558574243697409075630290123364942756452185344974413786272288089663787317804636896657144109749117134983387440145972725857481312892129392191782569047059136344088132773612105494454353896754555199962749118743405705916410131243593174380639628703303474153383584101800756361266638907876202421872436829416987101784449432529087131117127593111109408408330326596143668729734936822873252353393337161686918719695750729144997388301699466655080414554313150861081426479911257162813648819920791156697011510699720448446226183885263882764366934830435735514505662153251892324860031933652269146145903794053015388210496959027608362475113256294540977598639729895357752488903084645638410983646002125062309324986654790392872333714349042157965960056861414464786831174881119019713493186467126056064448193716021826041679598581583239369429140855079709241497444664786182782490574)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2572472061266967941196942899735804744732035667364178120300667718630690579582110114432806331361242301268937057017513748666,69726994937104720352950364970524505223824150841192140115793903985104687584006125381128740435765864758,69726994937104720352950383065357677978041860675754933776822123221923016876234132764156542082118428983,571203542524704830628966090108234953231234192384007145405811221384898115811123105865385721302493807356366,571203542524761869131369538064171656788143365908325455337523816275421991092099049353561636791748986513876,69726994937104720352950401156988022528426941904197542292241927302368452528322878400789693225727273436,15992337522531031449554256354042556013071852422409751858918612270410277407903402988485327235771897496781775961903269757714154621348456954,139941168357761848810986470990638133758964103353396667905146106811630891131229891153138647757230114761635573223939272369925140292347459906047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 453140475360368533562725723273134337351768269905244982709618795105210569550621928185225397434899421389602880870734963724000466234663267722958638226791350917877072663314212251050731445461868977344998972877380135148885101173418497248634090145750899735376868081948681354416038166363472159777922971495210708142441112741093761411653930917422280015595805005795400819804693918454616301385166568448472419497826551220937914578959973174592380488555186021611155227820743709837830706647269427300477728250127002069057988311165124010967201127764637407482295920820383643016595110050570250117443077178586529612831456169731862546588488286345140535998416320783802116543978121730690110677185942238816141103448379527489819766297502002532525588653011704689005960862699791021104914320367153338345435665397223789848383911109728580780233859637279909620878138774328083548804415133508394041128569077424709501988621291074058389845558907490415544873667101167178144050067334866921304301427401705462624109516861369661271738371664383506726136894074619060604523339921878973160035550350830735955079890634938441441536066528835890521258618882904677073837932689014066814905120371213665031024750091632042153744747131253616724682578520493292232712344425781489399944584156657186065176662690193919858235286354795734703162758585641894675963299496237035119295552702311683641873820253389336704709135962184876871110902688672275932316677341555911191223792232552650648973825002007877741659070988831591618737446502862801206237399091729567993823119911433528573653769026125027856408056326944852293415625963987760246660213889901347763741727508865257938228389914314398655509639298057264260037633429832068818911493367052449801662359558156399041235498337597869071389106766465310672387735851912352828866428750259294026891543596540137163739668100789845235795316541042900361181545589612107514413674248190823802089558227498646864165307078396794150776953361012872825291960617373942055183007245876222846809126008107708329883066856224143107806784355467659819901607516025114481347565299702529251516746916051773848647977486916616719277191110054109845534773627217882567928427015037408443761647407859491800426048703031622652819380973930832224361761870781663847500613857829708849323737214113800701273180903124763248293741821212809657616767916409685905896856062941780175828436765950566855291531206054845315185291723182188617081388182555779943844079897667719989406121283363156764682120519620868639254450316856728414339215367202276741843597738193615549870962316441428351418174558987886985179801795858499950755076382478093052307155660360316516457353364326176686914788955329131584051632220678804310069616282129797832097371741339810693622059444241928349611209828036285550518260160886170338068974745750709296369095208754429512353138277108267149581891196717237)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596061658291058709761348940979641579753241270645497710913746766250989649310919964892181146152,69726994937097757645137462171415399564359642625000872241920315110461195777724988508868126144918039236,8511596061657441118799337179626748479046529600624935417197417229455604844040127198866444940061400,1039013191120293105321190687588086717470986815202923907485318686893012823372404027946564692798,1039013191120293105321190687588086717814283776019842599095035855328438380731928977955100928970,1039013191120293105321190687588086717470986815202923831260737564854862183023293823015800908771,1039013191120293105321190687588086717470986815202923831260737564854870645504031125420023852005,1039013191120293105321190687588086717470986815202923831260737564854885152613866500970120326131,29089035098832205486964104026010607035533513153230149004670227611025470075412636953426510519365639778701582971140800698756087,1414231471746094094540954632005750134292587280056850310830880494347554373395569099349515251126269961024399583934900089530032530238463]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1436027490466039223753149586086293248292991952114417995696697275195669750046421630854918708161646538179397533566695452666806880421038208466669420093902709380150400634520684120941953037462429925617901882207624782528600423935038789797525242199646090196074226891934888947024728700623025678438964006705498276515395592271927931358725553821359808137788664029618624368544494563415242330603434120151314534033068872527777949162919597079708631841746157046040673484160114361904964905819321757875485945839418741627605105781735946046764378638459487203291016253273255898001140715391134799633808994852918419808118292770022140836062580958927830864826461053077637550354575284694444176821597934927726605359386685263018674177873594451318742699656842950230122345163073464523925050663359845178096911493867405965568798380979307511323874703242553759956411007577092671337308699786132188611019768134731198771552440572573455613643196691810567509429859927512582720181288511236278196282097592567378433045188884381167542399135531711035463224851405054504202898485202999621569486764897397144005187531043925098193610846533620061720747251041276515779869340277358737017870750737077305202822435834985009742746330302582613189060411891355634887917133243697912180986191792852472634395833246012966950267144423527622694597669137436242643799675282706899864794815535774594851077196211258174967872535659732921580663447936994114961089949038161576758531107298392824119806558514240564998267762110186860350326700567339903106355329198795722732811381247892162832994444837586312888983252943559322665013781212508118408295254221675165558208886834255387604656777182173970994557692799554865853030708230836024849361606274321242957988280125338897320821919880442472530327753944703760700747952864676581017425070046738293855667178929969405803871172659345969826922628961024458824804372222831723036164579890402181836186669093573502124448453658556390038702847658693710993896781459782695671786229857864088673225287767749808907078905636092640047961257858020196325345105546761496457400725398729969513764610626626660111686631937429951322897257479930136191461408111991358521471279914818494743938737491006560888222654439932496255857551035757489642656849444545605072843583582957727812474671090487286593595230715803046725401167734100629670450505444490020393872933935860770908690061362987250003063991777736224451409931815268995270423107167761080630718009389041448979431345983579422594829351343934758607630430714375621557832269723986564691629193449173881569135419459698212421597091743442261857554326832991831143925982602034428671876227413936784356339969775059748423115670818998013750415884110557338325949687722268641490403804372441653155116368203296770080238593099335358715789671966165323639236432546617884776290697584385333814940920154490068325484239645899073130965599673726480773543445850792449165206147337143404384185750851328771060800801429793932589559725649962448063907646241830566830925222168356085716895883284167867621222263703828837609514572313758322036300580712)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126832664931676404458153160105967616878782570215200662995695503522321896180044699298540600]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 57 s14 11264 (Replay.Compact.unpack 57 11264 1850048737989815403199623283383850910383078285174593782596034153239367622877017418359266615661000794744922195969498251383291848294235216931763357223254226642374844892654055323976882145610240732081960639745099358703845341616131256002648711141590047449521611865463155769932940315661343226581046784471005)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180072198778532852125043970929669905081729136390832136 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11320
  rw [show get s15 11320 = 61966860498547015211501180072198778532852125043970929669905081729136390832136 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180072198778532852125043970929669905081729136390832136)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180072198778532852125043970929669905081729136390832136 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180072198778532852125043970929669905081729136390832136 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
