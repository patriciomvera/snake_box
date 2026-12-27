import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 663578176264681548157429039108) (leaf 4243725)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4309263)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4243733) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4325655)))) (.fork (.fork (leaf 4374807) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 34636831121435) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4276517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95111849812011))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 98410250543155) (leaf 757673105447744466510940487698))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 100613300346931))) (.fork (leaf 100613300346903) (.fork (leaf 66528439902263) (leaf 31339772813337))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 59, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [11, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67624059232283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 807196751205662003570263212038) (leaf 4342087)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4292939) (leaf 61029271330831))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856716879) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4260177) (leaf 4391249))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276563) (leaf 4342099)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 4342101) (leaf 4391253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65427317907479) (.fork (leaf 118203876040727) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 4211031))) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4342111) (leaf 4391263)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332555800657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876711))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56631493189671) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 62129722712109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211055) (leaf 4292975)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129454063665)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4358519) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 137997233135739))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70926889590897))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311895646339))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 83022725570691))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136348821))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 87421711769627) (leaf 102814874558491)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 102815008776219) (leaf 120407194820635))) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 106113677910161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 131403384938639))) (.fork (leaf 96218475782191) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 100617327796279) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703145) (leaf 102816351084699)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 106115691405495))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 114912724066501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 114912858284177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4522451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587987) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 134704738771029) (leaf 119311307022421)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4424149))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4522455) (leaf 4587991))) (.fork (leaf 119311441764553) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538841) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 121510330736797))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 122610245099727) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 127008828350631))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))) (.fork (leaf 4473321) (.fork (leaf 4588009) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 130307900154029) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599635) (leaf 138005018599603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983342708) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204310421687))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 141304224719085) (.fork (leaf 141304224653533) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 118, 110] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 141304358953199) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304359002305) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 1267728283010415679234809266304) (leaf 4424193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 99517815234611) (.fork (leaf 138000722780211) (leaf 117110135758901)))) (.fork (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201686040) (leaf 1138723)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) :=
  ⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 16 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12886106176)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))))) :=
  ⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))))) :=
  ⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩,⟨(jointC h 11 0 37 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206))))) :=
  ⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 12080144436))))) :=
  ⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 131954818023496) (.fork (leaf 113263388508236) (leaf 116561923440716))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2302091) (leaf 2629643))))) :=
  ⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 18858770448) (leaf 20335165456))))) :=
  ⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072583696) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531))) (.fork (leaf 3121299) (.fork (leaf 3481747) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 18321965080))) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23690674200))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26106593304) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30669996056))))) :=
  ⟨⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 1 1 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (.fork (leaf 2531363) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2891811) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133305390) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776))))) :=
  ⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302147)))) (.fork (.fork (leaf 2482371) (.fork (leaf 2531395) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2744387) (leaf 2793539))))) :=
  ⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3186755) (.fork (leaf 3285059) (leaf 3285187))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 61 0 (by decide))⟩,⟨(endpointC h 32 0 1 1 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579))))) :=
  ⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3793091) (.fork (leaf 3842115) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4186179) (leaf 18322358344))) (.fork (leaf 18859229256) (.fork (leaf 20201406536) (leaf 20335624264))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 41 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))) (.fork (leaf 28791341128) (.fork (leaf 28925558856) (leaf 29328212040))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩,⟨(endpointC h 35 0 21 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31073042504) (leaf 33354743880)))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 21543616588))))) :=
  ⟨⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 38 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 33354776652))))) :=
  ⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 18859278414) (.fork (leaf 20335673422) (leaf 20738326606)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 22885810254) (leaf 23691116622))) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814))))) :=
  ⟨⟨⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 41 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26107035726) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 31609962574) (leaf 33354793038))) (.fork (leaf 18322456660) (.fork (leaf 20335722580) (leaf 20738375764))))) :=
  ⟨⟨⟨(endpointC h 38 0 1 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 42 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 29328310356) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 18859343958)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 24764923990))) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 22886088816) (leaf 23691395184))) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31073370224))) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 13745036271623) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044)))) (.fork (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 663578176264681548157429039108) (leaf 4243725)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958528860065840054278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4309263)) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4243733) (leaf 4325653)))) (.fork (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4325655)))) (.fork (.fork (leaf 4374807) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 34636831121435) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4276517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 98410250543155) (leaf 757673105447744466510940487698))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 100613300346931))) (.fork (leaf 100613300346903) (.fork (leaf 66528439902263) (leaf 31339772813337)))))) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 807196751205662003570263212038) (leaf 4342087)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4292939) (leaf 61029271330831))) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4260177) (leaf 4391249))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4342099)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 4342101) (leaf 4391253))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65427317907479) (.fork (leaf 118203876040727) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 4211031))) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725987057749) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)))) (.fork (.fork (leaf 4342111) (leaf 4391263)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4292975)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129454063665)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4358519) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 137997233135739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 79724190703633)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 87421711769627) (leaf 102814874558491)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 102815008776219) (leaf 120407194820635))) (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 101717107876007) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 131403384938639))) (.fork (leaf 96218475782191) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163315) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 100617327796279) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 102816351084699)) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 106115691405495))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 141304358510783)))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4587981) (.fork (leaf 113813078204559) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 119311441764563) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4587987) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 134704738771029) (leaf 119311307022421)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4424149))))) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4522455) (leaf 4587991))) (.fork (leaf 119311441764553) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538841) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 122610245099727) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 129207986053219))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))) (.fork (leaf 4473321) (.fork (leaf 4588009) (leaf 131407411962059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 130307900154029) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983342708) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 140204310421687))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 141304224719085) (.fork (leaf 141304224653533) (leaf 4465183))))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 141304358953199) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304359002305) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 1267728283010415679234809266304) (leaf 4424193)))))) (.fork (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))) (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 99515533533201)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 99517815234611) (.fork (leaf 138000722780211) (leaf 117110135758901)))) (.fork (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 1138723)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1138755))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12886106176)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 131954818023496) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2302091) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 2891915) (.fork (leaf 3022859) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 18858770448) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (leaf 30133059600) (.fork (leaf 30669930512) (leaf 30938365968)))))) (.fork (.fork (.fork (.fork (leaf 31072583696) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2629779)))) (.fork (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531))) (.fork (leaf 3121299) (.fork (leaf 3481747) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 18321965080))) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23690674200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26106593304) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30669996056))))) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (.fork (leaf 34293874712) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (.fork (leaf 2531363) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2891811) (leaf 3022883)))))) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133305390) (leaf 30670176302)) (.fork (leaf 30938611758) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (leaf 18859065396) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 33354580020))) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720)))))) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302147)))) (.fork (.fork (leaf 2482371) (.fork (leaf 2531395) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2744387) (leaf 2793539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 2891971)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3121219) (leaf 3121347)) (.fork (leaf 3186755) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3793091) (.fork (leaf 3842115) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4186179) (leaf 18322358344))) (.fork (leaf 18859229256) (.fork (leaf 20201406536) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))) (.fork (.fork (leaf 25570115656) (.fork (leaf 26912292936) (leaf 28522905672))) (.fork (leaf 28791341128) (.fork (leaf 28925558856) (leaf 29328212040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462429768) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 31073042504) (leaf 33354743880)))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 33354776652)))))) (.fork (.fork (.fork (.fork (leaf 34294300748) (leaf 18322407502)) (.fork (leaf 18859278414) (.fork (leaf 20335673422) (leaf 20738326606)))) (.fork (.fork (leaf 21543632974) (.fork (leaf 22885810254) (leaf 23691116622))) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814))))) (.fork (.fork (.fork (leaf 26107035726) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 31609962574) (leaf 33354793038))) (.fork (leaf 18322456660) (.fork (leaf 20335722580) (leaf 20738375764))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543682132) (leaf 23691165780)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 29328310356) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 18859343958)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 24764923990))) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 22886088816) (leaf 23691395184))) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 31073370224))) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,256322381096642822933975042,290172600616895098206425092,281815159004980933183323050757386932229,43893531317140859200334999466348551,513829190448619188720341002,290172304045878823540396043,29856974738307892275596510602104845,29856945013238511299420266272559118,249914984625692740376979467474434691087,3644649027684030516660369002538,186104251986542214890497141950568992811,186104251986539797038821883895200616493,204715715923834479875035254791665913907,252573765106094788093570493781053444149,22717804197570936019325552790081593,2795589178279578608743152335584827031729545696354209435709,43567507215594198805125342282715199,252573765135816230549585931142220648512,2069084283749178021665724448001423702396994,42512821916204311943080085215842371,252573765106100831984798803976665862217,65041907921175605201674990179909239969990794612891,3763488851832612090560235606173,180786690887057399296261375476134842609,4536095224758256227553485590770,32886730854116157514563312765433374896712696566006,29856974738307891843248747082846458,2308629783299049774904388932634775343337737,233962301564917945434038904101108486416,36348613619248819020206102291976507,204715716399240931661029344854877540669,43567269502090665129625028923593023,252573765581478272060221599536183152962,180786691055417244786286724495748370756,3169205089899514502266808701253,281811994949073091083036218040371122502,281811264752620426047860531181550571847,34400878286054996355003299541553481,139864740170,140940972363,145237709132,3644650234838908657026756776271,35421207669742643482961,281815159004971260743622292214492959059,3644650234838908665822849798484,42269670743487100654289191162679640,29856974738307892383682901658997081,2951377208353343733151826252122,149531234651,139865002333,149533528414,29856826167367962444069992996016480,3347527697054309484932488565090,146311647589,281811264772426257750606996552715342183,3644632100508856551023087980904,307072357253233727294579514814862135658,142011240811,285803329829589708031888176537700602221,30506011840789780518678424959226224,15578396065443909484708332898619762,3723878398533872701730916634998,30506011848043778176203174583112056,28337441763843861025146,10397551317006367000822953176407099044461141174114772586878,233962301564917945434128989302559871359,212692057929625910616795628322530791809,329668097554835392535778668967513035138,2206991148294064896001969964121238533673771585601999573379,25962752021863400093065534578921872,25962752094399687139706233443357073,249914984595977343288003923809345999251,212692057335377215059369014069516308885,3624840776063483376198047175062,265862232723678548598829126245079847333,25962722379003041012121119165551016,34401264525765547754731697400451509,186104252075671479867369263687937561016,43162096766047774152942870219264441,186104251986539797038821883895201075642,43242750948432238402841872903016893,285803329997958015855437189731939979713,30830530399284353119650688324735426,3149471794041146863022618120643,1646051901543018563886380842998434362156833939146447239542096286724325155243216190287532134852,1654200045448356510040705925718739865473472583381099578765225985954677167667117034816085365189,1670496333259032402349687698523109508406140893993917850664549066823395660903121868089210442182,1646051901543018563886380748632036397601459003567278366418569246871566639569558388895510041031,1646051901543018537651904246977939924886860844255034946190370692831712170825301710939949240776,1572718606394977048497454154851710007567469564772233981770462667394972389478343631364894757321,15553694618489882557889276305019279619401743902523927832139784346566241167001762445046249646461386,15553694618489882557889276084163396522103702704611740239274969868130754057549392679845474484883915,29856945013239396743135804331037132,329669314529127012267078777397937967565,297767842154862020708585894520412967375,29856945013238511299349896722158032,25962722349988821341376621411570131,314022468306305668797338186330953905777848085136341033438293746049291441906409748525629804704910221960132557347754453,138792767958,32454242362093741088905258800255449,25962752089568706389893164498194907,4679299418722177576979073678418285380224131395463117851477017493768558188271167175683636934702789364664242653,4912455596463784758257670164959,36348603713310653097934644749570528,2341300878207387803441047987334787848638948,148459852261,212692057414605377573507233281307840998,25962682735907564155164629111149031,37321971159045143031472553543995881,297767761025218770251015761027040023020,571203541723673010592143075866656806137040354313448143223786454772304076644739010505543552587346631463406,25962603507745050016945417319125488,36348603640774365979220955191316978,34887794776707811614253449079099892,244597423605431251003163465779297948150,25962752089563983807211123655053816,904032306555553959086944797447808493758212629883982331,281815158995077412869076037362729095676,42594189297145527381072347183256062,2308633109533035717869213978804436392481279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 159566665478092035677223956088049855777433800748375105517920092973683656061217600542343575939161995123862670830829932260486446761625140891237204553883460019533017062468786320995020823202562768271854955205156045079824447971397309676561890818113288993970599355933413804348715099829354527435392471184050581586020059394863669321955947060503028577397873184470779723296476991722797420698578280329035827257991875919637393520795888986233186847191338118173117996629260049714835952679143046614407304078021808503939975547000601264980380447550162271909608040349527860442590515093304836115375616832523584981891373003141498542475243752369576538784289879011603889353101873233787719806627334188316130031741662138698019515295711179549845771921195564553587265306706676269708134262714656917865110563357419731896901479451048857583424319907473824891559699256291859172605561028391494505717721908662627818400569463398878587228209686312755322461264677572613658385642429160230608055952427128433948095379348650797593181274168423730249866483462017723455837991494186963430944683050423574854377530242143091832364914692738831795646303746785651854797146311874469228274647427785389125792617810298800234179394168724873982887875157858523497411681724763184979565902662623119399146899363443785915005854446431281438814975606001701844733516867022483523769903025328042531424384955342630865330073917598834537381622257131548413415441457815239964507188159773719499286660233097349371874866361977388450618571520831934668600357508280004690789176111246954799279139203689589469885327625206608930161307375061281301937606492951337209237739891809351837156394307233537543178772110666467992787428488792131487307658188890531649117833729206681225091054939986063947020452943466347254348142524362343743218127267519641127813776600428717799399298581796497193334893250502216616451288705459157363529233142752898286911752009749935972483379207094920724115770882179466170108948618523519957360250092877382779825992970322419296943883905245560638137236328575164911571221204452481408519424420026819363418414743856709730894819785361325510225631155763498411329042031465143738506879858965449347171971006602902133603074850199115720950231549569860283163105469611621544156931233219722127398267408838747906158857984846189681044674015554811229240418281782037615471123331836453291206212141500536280175152068883717462967611272226119955899612509994248010483282997388337440553542946550472072667987806608795163134552201541266102218649098305287540505525074542525522842649249375972756818103320244583718835821673053045859116028494853667033015111254739776225647623569953346598190520377089496967774572634204531165560418064434665211393357976283441753262800318335490833045555608429457658419533036848309387734183119609207090300878822534570239714658525104660346930693764710310619241093139912394654440069114046101387469562050571363448861053737251152832706184584418479861066711395669226264867924667906266650013718965974402315992170859548833695231144121124104375491646061050228381340112019551747688347924326593726626739455014671624233968864242134348311031402737292262883196863577735900788434005149821436222496530082722620700493030379749775838694557619654560666184677374286372765121138265343395481893009256753532593090720445297498797845579813200158087691139035637711539813080097765387181976908635523498111761144006862199811079542926655523888604501593252684629646)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [281815565128544398711162796566763540992,35374632025900666463176820036080130,200934070012575508286911712479496630566584351021396284963204253768501787056830858019475979,1377018814961397306686435673510585542567921425727230478,4912455596463820795857493037583,10348640242513888695765120031128780664122118681,2269384910301371290001262580287717338647071755405984179488022701074170793997404784879616659994,16415090794923741379123705045641839308094575136,44542568424457712653901311507501602,763324775410500360722832450866532190353205511896961590,41945152189828673927506035142103609,406483821677922467677945735255852891319205324117547868250786501189,38133366589275718217158620500136525,30830530399281991810323858977591888,8965819794361908428420703800144429048618816084,30830976061325863755319075577107031,30830976061325863755319076650914394,2693952182760441666778899550813,3268289863133308068728265839198,40242687689799242288995239051301473,221258367996203609252172386,1137509385371621685994188157317080332076561649256305252,4912454387537965143628763894375,34400779250852148744550678072136297,200727545010068633427437175704557556332,2236792334680019512620967449273167288070248261107329199477844453884500693201191397580682302062,11280364530980378038400388012060403033425221266563219853939,30830530399284353119650679734309493,69726994839306601232521098028362865262557029496719882487511883524522214308434237616897741285582180984,2911758290802529200292499755641,291121621541477460303176515840265359996,3704068939758483449699226030717,2674044785497858175912212894337,904031575804392245143645056591249485087655456158093955,265862475864968302991017218532130722439,24502874146735860711267074377716360,256314707251160942759383689,1481023850745307100354381416260042962178700,1101580559825538042718301262144090851154053824177017487,54640601848978628977417979069068260955063583262370134439269011,252567355894381476621533790031094125206,265862475865002157194043504385235358360,1644360053834124834132871930343372253205150,289791419692923541869961864077247124128,30506011845625926320801136804270753,34401264537855543892709526683783845,42837340469862738669863241236419244,5189572799381311270169442849455,43486615319706200879726026239840946,2232718262727350562159778708524097880856346170645716255840123830845204899637802798995828118199,2249014550538026450849926274031372906144757917795043745845212954440039950035909492645295297208,45110396607160740651623352146137786,45434994447018386152554990564086459,138791064252,138792374973,138791195326,138790802112,138792243905,138793161410,138793423555,41944676733798531495709248820712132,41944914447302065171209562179834565,5120248157181329974775091892934,139867361991,139863954121,42269433000960491897992718200410826,42269928198736575439057253054943947,145238495948,145239020237,145240330958,145236660943,145236923088,145237971665,145238627026,145238758099,2204199759058667735240672318258617237493424766808674219467666206694830592404978010281747944148,2204199759058667756952020468886366586601625613134393148331217864554243561441116085109260554965,146310599383,146312434393,146312958682,2220496046869343623930819883765892262781836513958001709472755330289665642803084703931215123163,140937827036,140939727581,140940448478,42593713841115384949275560861864671,42594684465900306836864789362381536,142011306721,142014452450,42918232394773811676058716882440931,42918707850803954107855503203832548,143087669989,143085310694,143085048551,143085179624,143086818025,143087211242,143087276779,143087604460,43242988661935772078342186262139629,144159052526,144159970031,144158790384,144158986993,144160363250,147385389811,147384996596,147386045173,147386569462,147387486967,147384341241,147387093754,148457951995,148461097724,148458738429,148459787006,148459918079,2253088622490695401311115014780442313358660008256656689482933577479335743599298091230149481217,149531693826,149532218115,149534053124,2269384910301371311712610730915466687755272601731703108351574358933583763033542859707129271046,150607008519,150605435656,150606222089,150605959946,2285681198112047178691410145794992363935483502555311669493111824669005844395511478529083839244,42269848960903835281478738002481933,42188739131948003989034980151104270,41945587930209488362755018442871567,42269611266746657269405941041074960,132931562292566370073920231939003257617,43811946032154885476094455557788434,15903033485536136137873670581392147,44217594224227918884573400583508756,44542112777886345611356556604085013,44866631331544772338139712624661270,45191149885203199064922868645237527,45515668438861625791706024665813784,130277650353135780495500193928031900441,136926386599331871045230000882409673498,44461379309302662587322272380752667,45110416416619516040888584421905180,44217990394058842542234905365320477,156865131292377609901809105535169205022,45435014256477161523720047385776927,25963197756440607443559670334100256,40242836246231619887554211526120225,200934070012575508286911723998832319599222892962212797795666050625527973052150413853463330,201928716485395081792078360073088362484554758713513132173489500238608052693739872414077731,200934070012575505084460967648674307237165630402225945579879234964808614602697962761229092,37159692081219635016118158491751205,15553694618489882580126785634519222425562135730133380728484505310740446006065234308796824130163494,15553694618489882580126785634492262478894985090338713713397485680066808861642693736315720519914279,30830976061325863755319075576124200,3644646608061341711345616720681,4437085414222491822246174429994,37322020676646271670718814619046699,32291636424574613711617968346075948,3169281252668908119266956415789,3169281252668872081673844429614,2614616411533125862831633339183,4437086614293784211702045217584,4437010451524426632295009489713,30830500683885788332523516058833714,30830500677841897104213320446415667,3723878398533908730527935632180,3723878398533872701730916668213,3723878398533908756916214698806,5070913132041662716939237069623,4952064843050818288247934423864,3723869935610413541557664486201,3763492480381300689683561190202,3723878398533908756920510714683,2614616411532981747643557483324,3644650234838872628229737812797,3327718237245794467389037351742,4912455596463784758257938600767,3941811461496542637806823084864,3941850147122770305940413682497,3307889435804919377075756274498,3307908778618033211142551573315,4674761435005335321266384278340,2753282622960706511864854680389,3466384448673483194015612343110,216680227991626147811965585191812043591,2733473164185317259833700913992,3723878398533908756920509666121,3347527697054273456135469601610,4714380351965818014969986159435,5051104882929962842485103203148,4575694797429831507103957062477,4575714142308998702820923478862,3565402728330794740662689600335,4575714142308998702820921643856,4575714142308998702819847902033,4575714142308980677426222142290,4912455596463820795851050586963,4912437462133768681051288769364,4952064843050818288247933375317,4120135278462438790265752261462,4120135278462438794664872776535,4833217762395335503453115126616,4120135273887592216790255014745,4120135278462438794663798772570,4437086614293820240499064181595,4437086614293820249297305211740,3169281252668908119269104423773,3644650234838908665829293298526,3644650234838908665829292249951,3149471793893482829642153792352,4496476307207549781085215986529,29856826167367962444069992995918690,3723878398533854687332139701091,28559851265248772635984480359682916,25962603507745050016945417319617381,40242687689799242252902669551702886,36348613544294680262278551577203559,3169272794910591342927906902888,1094463083951787896189621329853276509967209,36348603640773628055414814773613418,4437085405367964597072870511467,265862394982951749853871815225852302188,25962722379003041012127721604518765,40242836246231324739633639013782382,34401264525766285732600836907078511,252563461602398424272678468130918798192,37484418610013882726389100929553265,30507200268063640538086415674381170,244597423605431251003163463579737822067,36348613619248818930118715507741556,8163025648281520866148170211313789987959608181,8163031092799391482312879225599747512035709814,571203541723624121728528856295696800645991265505989995822410705940707250496907150404967325571215127942007,1269232338501753784280145374108639786889889920920589176,168823957093254055133703095283208956804547094123385,571203542057445441323473280199307571017499223967009600755534621139836264068240371446447301820154561958779,35374939035030261663501614721930115,154205296027628878716593712164361737094,281815240302981611722361493741374804871,303082807254490927556011996220332708744,2308633109533045621389528261846635585475475,2896563935180329289225474785376220488995745,2341300877963929563555027906908830953804727,265862476172014914599450145013847561150,281815158995077412869040008558193939395,247859458934640286225929156,30506011845625926320801142173078476,422945896869375529435519729875865397675900702926622825308891124689,20690444753289555575270422898021336,7716978063244842500253193662613344449943311321,127827554260336868687525410773930557389585915134286259483452428877388380351192690552476655,38332820820253027081074075946365800648180736904705053083924959803455221160227884054803374280972772171766157284336,69726994863764960002835557638192166290519360204181062354399286136132554445849924834168617818555421683,23306484906118870041380653013374798415026912915723234298187728555128337894399066598407045046629583831049745541310667625376127901046936575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10530688506008267962999116103706094072371741407007049190082684447163620956099981682494318578293854280591741004066955771100731517959285891377005207949956278030410742065787527307754466553458337682080499411487965382009247023179286915089912499524951942242907198514209831238963262049241172105381169301018851581393647449190240033748767306507124023977637027611139210136291951138683568962964089152889763480548795696383745979954841047720556062410299298156914056995969523859827034424592286178639198241469454573836913427144071307073033266912615114207445083076008504768763643854510876941261042810677819460415968658316325043717097986770568293119161794137689455411496131726836321260634329292929759530658876476284012579334589719105744545282842317081705939489827566055954466738515053123171695230350821544325462984330293337938555498725899264968735369186753122137930324747260836043834395262394140377024880164298150868405093590812008445026353288603813300195413643919808474002367778468057679086970181510875554064334293409587198238309793109062109515052669390144502149413571972554744383795881182422709142922201699463156544393864549023186718979794472820193593524048495023359214006224141123926446931774357768982372451137421612752522250529934207864252484259842630603297189591623961808433567490299712179585341628404134383483786575789736528311748767654223281290239284484864286904450762813090152078291733046620151883794754318690088236352952037371948072855317664405566826982691348369823422208590438479903726678276848304233855487047130399047627495521179540097174466532754180260591330146976298073885534734283871432554040574467794544776398963730519112459311524372077199223749533987263842047114500967708756781279698041918172958308823968595702784015730029971638970279883150705172305797556057653725327770505946141069437286613063559772454605528333442022587969166508468596816394529324429737350271547076718585686736961562492125372282133114973988388516651186372697491110284570334557432469295486888107010086207419186823941166808586778843849145354301127407985948614580427248606283374223956582301344731327186790691263039903096696643293489508537013780067809657945181763012079073710520960598938533134346418209018251284754271400897392430118975780649273546823143463361499206209636144786110772752705863660631940941671099482065200569347738112777413503707799986854635251733522047138050914754009211909288953081839942158825354538928376332540140453958973734838628755044526966463448356403172846116433209806528814729156942372058877295456485429944297547396358038065275352698041822995945397919366229107828452543368126974066400259575663597255776845117410648417630758469301657327862525043038368473876754071887390490672321966306813429104067532964339457212088255836065715313020013795709519541655438987421787297983313044557589569862239662733937013209912531599470699319125410444605506426001131899922991927843992362801712012603599463632826446957036145416854751056662023096263574203412518664571910941851859488817553598623466472514901765730060645512767334278455333523476836929607793342245215287209908000766027421853694654013196864559570910013267456217285972712776744637117522408933237860779728151509451961695987004037086205128284595946570935097048830467079535293156493094128068387611832278402266491728195006669467583186504304177928270504648799066066972845982275141304264890205056159361420331787435708949345396804101664998067125556737794449060916658382124321815640474923949593023450596679147607921131331203715453516908611214735613614419809476440908967506705557995955839969581087347513714250747826030718723638147421916577871034056920624143561689190963349690180771864351711568974375465217432773454840115428623785925159065875800581928003562213084228361579527275873452069903403111961912669454209610999940714387383654703142021243129307731011693200457185037853302003798366169009187610959999766388299618297945012850466513346643810962365052784172283662003049133760547377937223877234185644157743181763514948877254973619571122831359386729859517756996473588536)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [8965896032901141743222953037506570722344703011,4277165383049748657286960279497515122713403342211147266688029879054099932242757346565652015837652765242320076673811485738,20210686063415718736124728854793755303109375982223477184241821890615219263,244588336937369961579110928389862036544,5787304842078907444896863923621664292148610783180218963050,1904778991048587392084679168059321455497736184141188519184244307548442625533809801,297762730957926502660739688002582123658,372202987712335879953086845153663128717,285803330275256584802972368094839116942,150108592584283913414867134953599965052420432514424398751427178237707325518264297595062196936513950863,2308629782974481707271758689476028361086098,163707095676245912167820605346989001079831575925910,22068687928581750510445708561355927,141578684752969146859654903991028683936,30830976061325863755319075576911010,1263261749083912920786357703147558789715108,252563705030931376126233574522846287014,2204199759058667741574267040587698574171472535781714824764215579852634304170851422856438617256,9927211731502707763148021801948523328952513063825004818055351652365757138621759676363647049649607809701254316,157130338340923956260304210153492876997173915686062,29856974723800339718400574065513649,9278237154050159505844581954468469255332172979,233962301564917944548451073376853660852,51023910362474708535125425297247599676760350224656827163432912362144797902,37484418632984506334753980345160912,8965819794361908428420703800144466432014161153,422941277829831437696363803423113774019699016846778463016052069643,303082807244587407241764982834264806691,305740289611161948329642283204863235365,303081428020921273522829946884962129346,33270094733347751654631548459991908188070031838973471338401670962609521861486284379588,70273941129705471541191772633454078317950339652494186527117125272679588585778160080541812698061575656,2814898823222011153470953464510555282019817,30830530399283615249872336041448939,305740289611161949215212099532488087021,1904778991048587392084679168059321455497736184141188667762437054427893974369572336,1889908747433190621116348717191128712366354315255878348850644392955813484018013695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2791280798593128783572976651161035903602174418910998812265670386586885188174978763626902468214266753213349876495671503643575287295684780346178263049654982944929655703024812060067329389491086535786780143343819430758210938480247617620750957615523345293766828849504468433305876169175073932625987760615630351033026072484995644985076808124439724881537643549525727496502779794689030893163275453158564918260235592407146373232274152084059537360744866361621739968173352374017471567382602941762756295107030423330985404640607907098568319866359651523647068805253896723347293371152302036017801118850273410916016936042353579679987694545528869936819550427082474747922307008036263395636309049349909249588667665404012460811023899869239356812123748042244824292784436550089076800859077662489795799310853864288487386489679872573801272807135183840980632933001301294143078812068618992746964019781858948085482688783940168427204323612833687560411585161687523247668593184119779847571809028926274742284166053794599731206112420542368953871486996395799889202408204391228955816133977331069487729728895858725590245597217965825146502027420364181179950843780219863984932567080658127327093704625514873706261299538279936371379146804055646587415442478122188424597737106976216239737968206754041579254247390257749137394311816177963446497711592663819284261091065545153868030664204891166776147772406295695828788625868316240457651028739253664208808186062137526494954791006042756836862739622015984650524133427130078656388534945428431032795663465930279902730387778183649771301087576262815379715106682437660343412611551584558973005432971788523905419174524512206953220562188829129190532013939061782123504564051846635442992535419228149601280257187940549888046720614418674486068034637667058518812569243910621715054228379281121843982519546485421911250284538906188668235394088071922088630896460203834679759533960709410039448918902691042361240375208089679420914362164663266517890543645629368334543804726548778853703875271751846638479713393316088069169515545880508260715959978081265357521716413622568431366861616373861189058003290880655309353841633537668605031407316257271597781560448343743900037958368082370661117033991830482702656504682611658400408745078434975705594329648956355579019668731562277319658015900175808973251512697257281578117505298050449146358728461017383547852771277312339053186757929038225305506200849131246228421662153543361114824331358517873864467338123911200230928801493515222630192721313688305618756806036221287498849585814376825137191575817315336801466661711124365163080427686259259134026531228231187619503347744853035674892441350404185399921693425713568347048575886915336583258013798666563238629601140690051729990269145102615372624624516435202036636798042742304208478100689638256844465661426291719802240785917662309775563842433450571935574301715905266772263577934701819015153285352669)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [69726994839306601232521098028362865262557029496734848629787365774321533330891674843725663117841274459,8578361954309749943993136307794687294671672320861106753798477206137645077738450936989115637405384,244591987919657472651178308204752180937,36348613544293942248382821322200779,163707095806914341065460975316924850280854010992335,36348613544294680244246560344676048,36348613544294975356125141701793492,30506011845625926573037897893189333,25962752094399687247816819930994390,40378806032816190299258767146016637570081629496653860521416409,297767842768886324380384625457659942618,329669314667782341296265610299314706139,18323802805698719899275773309765620733938041078420947113211324803369336977146148364456995656570588,36348613619248818930129712503494367,18724300374933890539724839879672411755426048176362819507576395104836003175730018467586301047871201,1677031144686099795064038543006562897467107,25962752094399687139712835882325732,2341280274929994897358997897899396608464613,28559851380101300345954324523783910,3211666673355196804509224523548354820213675752,2285681198112047178691410145794992363935483505113117968006369530185663664465156544360470550250,1870125858939812038803995375987228568189184796573179603226890830860125028279928865295183386347,88790952781241733020228553818599091447841578653421,36997412994932088985341109347817199,24989711445502495691966087917868784,233962301564917945138945061923259389681,32453885830526723783090145503745779,37159860451945310204367207345002229,2253088622490695401311115014780442313358660010814462987996191282995993563668943157061536192247,281815159004971260741442338887001478905,233962301564951795799709984695933474554,571203541923946249589123424767697301007427195782885045482314809391639219413511336911377773367824741570300,6154876281482826839552003768441090460240063201800580568832,233962301564954217783582020451196475139,265862476172013705378482625205320029956,751327671079381300143742187551609514912241527158019845,29856974723799896564089489206974215,281815159173344405303593612030386640648,269408099156990343750078204944663368059641247310124810,3666789717468756055520180534594975302442822852179804280407148453795598,5268825141150053860269454464783,7405832655303098032860191660972618321080153553078332102416,7405832655303098032860191661111268814701209764465127921425,4575714142308980684023291909907,41378651200962255191273814338541333,305741587804222453913786439643521488662,200934070012575508286911712479496753166227620292504953630966425793236476555960632707651351,2482843722555726864727908406820889285629726,18323802805698719899275773309765620733938041078418389440717282736847559168540388355281333305743143,16414829489969283978913743081716961676645406505,3724022261739514582722989004596,69726994904505182023859803489912232234598565082605931466784981771959787895646854346367504340335302580,150108592584283913779169441578232813680145389795887795558477842680750127363367507193467449299107583927,233962301564917944548577176378059790264,45191318289781158529746954191280058,36997412993724048717548217946085308,303082807244587407094082820692123064253,69726994904505182023859803489912232234601377371308943665108061988577162118360386503665644776288524257,2040857530550542405960281356501642612341596166619417141245966527301367554692886471521003161722205271359217040317872896877556316346367]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1652843839041852104527289154790064499315007988649403290308781170601488581193662010977282559700234757777986002097600803346663765895082952521210394773199744139112958093705306387419001588633165968914352420696741057194297914687908708393908988419348917842154774546575495124153796858042271078818844972617302863964572777251594910352399314433263865234573103459552754775668217085114629881398099449582359086139292407474950129975398911600270968041031421243499196781633121588635575693314319144931914144149958457627631347482844731935314071916171648904350307440343524381029142099859016480070200020145088802880266598178844788570499444519950063901424935916011833460377236323258776243035906137597117164377917667618935272535812138921655142592713345592692036554651390086569413745843988849314135388986343293646068476409142402289020564360960169198794435473747958356701991680690993461899829964915157012420977913894605806759195345254060951644982743171592492918930018482512233215561205399758130057632120333701414286661177430887177491613872110717976430441675014015161489329186716786258063803138611629172302157864399617706769876561278831144250910072920431121938969549025555757103403603534139373071512091866424923476648766838364853293837405347391684635427292182655164363504597344865894781712371880388602138776409447525168153414873822582270114937824929627840695200482678329287595628531229905412995477639485739554914985220808962526916946418788220449260875900559912934043056618354079457554904262494970304280877295259093714905140664167282093417199734886907964596195748030082541720800059719462510460683643022236363002038716114757830981360007220160942707532805404888044636577190079352746720949325990492574998591265767767610765376280354141156678345257957498178699712528164217586032659144367962730004119562652367400621666059372919694226738451990660210501624818589314979669351421234362180284592595046238807862013517449491424273096258799678763489281838864128347988041518471535004782206286282484986328338815926700867315812295963238501523868779291134892172890779016422089066118885557022956488728253744709554418445781731884967492101140666963681829939843377619479386408503116043975672220995759601442896036698326477027596542812564217545105211289092677915120264457051486291791460454326123386907016905537067003618499865296789870895773900982010260542020789703743881162038114877052352669734107986030877374289811792908080372187962111276307535261893735512119676457989860552528414629311234927918049293305463487482354931869277385780977650340195638406585026505285902098847505820537812744341055742659840888408482345290688979282654423998541805796184189695638414646223684767211712917571023249926932265876460587820355210030960910960355785215653362225784053142602894100087306537596190894479696716657605785508695146596498345717902351512476700728330767827066213067167453012544496073931529999853721002316233193779057342540102457110230998506739667177551119054948394620655862685162734146074277170040768673673050829654313245905443932363408789908022658466952)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [134470283546630348015702813886870229444198434117731,19983776343620637429534239497645663155725277287,29856974723799896564157659196332137,5716005690453829319751669583890992020991286702870328944601574228400241,1039013189845394375627268957579584470186973272672974479888249726543991400566228303158507051132,4679299413800329355737750230286888294541286479800397570545217168988565759754878191106865785487255072004118654,14117795160804815050362431677700223,2703812178204452702422282311809,233962301535226727747097546739365714050,245260739499398512666779906751748642948,446096283949101959950211208,353583896776798888393265819896591227018,11683460271360928952060639893887117,4575694797429831498292830640270,69727028324115917615863506366115059986083376119326522982710761831140863033002363266832548526483052687,52093929536524157819027,2204272368494217291487616135313454644750563920852990340759584837496100924361941801547884402836,571203542057457666523999228649352447864726283648308726310126100454841039473980936481735443917421151525013,19148843016445345784024781799430296,2814898825899734948486219871193763530479772,289791500535351403996074101564446775454,180791640716103037802978328794078910624,3971604240612295381216374364322,269408099157023010857464874322448136472502234062624934,3644641772358171363418626857128,3836087548218650282393803440915119821295818922,285803329829580036330057194135986018476,36347989618887069809970807240136878,269415772397458143863466829732639541073837354066745520,29856945013239396436858044321011889,10073995642926072339891114764280784910052316089181805873246599289527838544168829628000716829929147011452639411,204715715923878005484186006542571313332,200727545634048443732645679314963470518,303083537579696611560004540344373090490,40242687689799242252957645939316924,42090562382721712192308020120067896026654687727616027453084891700699540834329339287231257566955017907080685263039,30506011845625926572996116450416833,281815159094115033863545688613008447683,29856945013238510993142506262534340,30506011845625926320801133582129350,29856974738307892383735677410908360,22068687852419423748623281525496010,34400957516636542958292661924272331,5138008103359584007850100112312975589191246060500003351206651818843846437458727293229460177830503495590058189,2955855452973851280429864148911689475487224643859534653605752498641157823613130364560518289872779732895868042074285474603163361319122,354244615769565360657607717522465986772,2955855452973851280429864148911689475487224643859534653605752498641157823613130364560518289872779732895868042074285474618557060978902,42090562382721712192308020120067896026654687727616027453084891701064916243662065016782178775134124690791687362775,36348613544293647100473243922864345,3704068939758213198527815981278,41965017434389698994899431035885241410077246356048445281603365106438445281,3723869935610413561348873787619,10544838494668413763817148472316243839324755123876230600934,42090562382721712192308020120067896026654687727616027453084891700699540834329340098577168986737802856738047760616,353584464694173729691511836379152718058,3763488853013491957046961412331,11240925983341441521007394059237973753093757165,353584464743682867896637870471059151086,1377018814961397298710094143134070100016189727008233711,30506011845625926320798934558873840,3644650234838872628229469378802,353584951580955029456525739244800514292,22068856289649154070303106226591992,4437085412451604391172205091065,40242836263157024156127160138373371,252563705030939839788697532302248220924,25962752089563983933305310782462205,40242836246231619959664587495086336,269408099157033899893044085076450046244453651451058434,42090562382721712192308020120067896026654687727616027453084891701064916243661400402784286317197636758464528226565,305741506674584039602324779197553580295,7780118508980313263227370753711393173607907175663171725335700376989011062149363223384197770350660125279394065,32453885800303577860326058170489109,42090562382721712192308020120067896026654687727616027453084891701064916243654753857077935456918477070530301237526,571203541723575227393994845081722373106282876640230576030160694733950089114966361340263243633154589989145,1898644362608628244644383012022981259630735484660487513842466513680030378618384792539454773530,289786957275600183955413381805773592860,329669233399483758267625721757064141087,42090562382721712192308020120067896026654687727616027453084891701064916243662065016782172729767120825902828722466,40242836263157023633650230003931427,4437086614293820233901189404964,180789044280397931634582743388680100134,372202663164052316589805480618274986280,249905248999747460172139049569671026985,22717804256813466701143979221195050,43484089617517742749910672974078077134029203806510,25962752079892577412450068075026735,37321971167507476194809173950994737,348267877318712142683245419468543039795,2232718262727350562160551811971180941915051447079435532647009802008248709169001701657552361781,305741993452420571576293064305409399097,2308629782568744379888528384419723834825018,529528192994876381141251911078030782210966599072189932323734655181671194044463574822389567055189671264801600233019714,30506011840789337598627078824827204,29856974723800044570455812831877446,212690515951494842859830994535776786759,289791500574969112473224703885473126729,69726994863764960002835557638192166290519360204181062354399286136132554445849924834168617818555423050,281811994919364948582176132473665362252,5568468863035172375288027318264156407355119432776715942428793637880188445117474958607046520061794901900481190177937037648,265862476172014913714006429475520649554,42090562382721712192308020120067896026654687727616027453084891700699540834329340098577168986737802856738047760724,180786690570106061398862620982075693397,180786691055417244786286724494137727318,233962301564917944991317048532981881189,455767690506018993347860840,2703702151933648721566110947689,2693930422095688636439908981100,26531462013439753939879664970795903701017317661764688587154577648252682751444706924911,3194239696795340544321565657116069997485593321511277483524021611783285153786501491,105262288946663110514090840460802215974750161441340379671894388,285799435458380911610000852155811404149,48253138119920250582408170266570806516929153382488046807852699540383343224162924351023230667531907131676037323130,211377857977181025784471791814897644547056164308665303168930525481796887826791966897871228,25962752021862366931282220647487870,42090562382721712192308020120067896026654687727616027453084891701065317678864344523991701997271623231495313922432,35537218124944732582975341588060547,233962301564917944548451073376585030020,1393932171823566777589173715513733317925255,204715715923878001794891252588375316898,233962301564954213651421278132237015460,29857420400348812579478538015906213,22068687851210498055109441380161959,5877966123618708124673483716232298558493928472908994039728848367294894,28161875327084692180253442547917190511824711013529607003575649190105881045,70000534789106101866842038838088904523061608309480252149398282697121107572981891120105978877134313962,616816455482129970418770840594633005224167560725321587410950325491958864640242424913672508586215137683001076848286373934237620860401068257155147468187474413,37684023711233440776019623618141216153215526649596531896455638116320147439363188416668287332134809681841345426456288925391359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 591414924611433328093770582249799545003447437552737281698987475052066120304825573760716415557884493015416440608950366226573280988779711496524666685685343716732698455948156166108059787436911322857932245136002709263917352862683869596078933732959050541107526451430642391936096028636408781017039478754532857861331174943726559721898271044871084698661428497265150771962830757427359109059761029415926475621828597386779537278641130972266853810909405284827015636081311530803641258343853288516876598566401515721716439636056201205555792674390883354412062961392552465801989455663592799692896772137676976243294275551049396354934577506091816127303494949641138923178114606433734717031668883805771423697276951720699317352965998509292544160441424716891021760301552370664952798975919366339003984428774723512291492078218286416574328406452267800873919523709010224836253976203111852853179549807564197543908200433895263186671490283887446445891122359655576871689405328243078613970897139988981330602031145458639602184493337890516866985398735127708773932291618915505987704772963976094544324079804989521349233773586581679730866548914305486628446371414755378643409287639972655311753638987062089260236707867516162094912242964043798182301661736890776055451602327047023780413631897554832398036926511447231853307089721273520598703732025319966631802017196678415113267181908907000324208143673088929177373075965477053402667216209929096621263759449631217996438484306499302771993242976526932706600734836756753053179245417049736302016348598335997594358104883231074194775806829769560487144656385444579191310351268748932724749956914179703425944094108575331929298711280932941498563016583536607398741473626128509022889394313004247866697988791933754111707175141227779158045317369328068800383539983380615373694270946523325444263643312763867903620379382704921488447890544916590896036593955486916327824743324014905836110420551857300651736827632293374540667274154205417674149975061310463148205817066416434476734146502074090380680338856606141762303574570044611124287751694731262315337178308076118306106505383255410732669012773016568151336205703502748805223202751833096892768439217810061702035220428253517203052793624507998494109117648695953815874189684187593568709016045343647802396077791652316418703911517851046812193107080499936828311778027786078862166263895870156333958304586093515882874360910063234962773774938620939372602758624645316919632275841427855636623925908718353283447798285593334970821705307310547442632664892969380783109875771529119097445850614893567250591780504702971644045396785294054966052724600671017653760015004593771505487823654385258486959584225805936962315619698114525066222687906036091590124122697405124488886697220880230991509646066874807064410456988243800295881626954651099004988151199325780521537058121761805761827851668379428545647048790442866546079381254684972727877826680297031850771943280735596420112305966648692152616933970794813109490587718338757647585822628835004647443607284663384175402383879996719607302177237130383053818955183761922135916148650722962113777187563690169786278868107028633261971115282703714262488808341191282519437005187191256618286876209860998664686364692015564792527830124413411226223042358675793863240742280118672254173885283739625549475214338519778147782087368816360425638965712927107055724)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506011840789485172573072236780069,233962301564951795799818071074105236063,5877966123618708124673483716254079953046857996860332274122132233689696,281815159173355286373839906644562287201,2177945402286097666895687446139895498152546,157130338172143902267518732275659071711016882805348,30506011845625926320820924791429756,28559851261621995177147189905332887,69726994839309585171939557653283300860106355652586669411915369377527740539173236133418862984767478424,30505942510102213065038216379013788,249905005610828589575067463879359109790,4679299413800329380182181946300728567210018208856710605259080261283627036381708960526179849685761795369999010,204715715923878001794837172006498736844,8511596051213470880781249295622102464075616666658525788800450729867674156670243240839788231760827,233962301564954213651349200745378913212,8000628099176204182125512216157435535931553128834471357120159803001164495924118465871086754094222946684115903,28559851264043978941089957041675200,2373951369919640836139287036114173219707841,717525161574549329067330228589518008473068374864370425005232397250,281812643986184034713948628240204831683,281812644075325390720066467934923660230,904040344814216246511890287541567807235314452946590663,2308629781919647840565619933301245562067912,204715716320023659072024924602246142921,69726994839309585475563097836118295164606782052760384219740346363958355546394411942701825629711768523,81320617685379923726515016870444799344606854901246495294137264525644180380989360047516934682225245299235253132237,227315350190566762419493051415436925903,3169272790188170816862733474769,233962301564917944991317063940371913683,135596104086640056495940246203259952085,10544838505994917615988695301111162089145938901406823226326,25962603507745050016945417319390167,3644646608061341673967591005144,25962722379007763540757770020625370,2874765256281948936106044741713923188005851,25962722349988821341376621411343324,4679299418722177576979073678418285380224131395463720624892099773595347136504305760166451250156199150479481821,281815158995077412426246040418568641502,265862475835275876673440246468148992992,244591987919657471765212120125478968289,29856905399157844589160423312858082,30505942510100885079679265815665635,3723874771756197643273661881318,2373971975063193693958798697673589622709223,84329412658686418166613335846423524959842640860954356273762425978046639774943157191698996748917423217310100364268,186358230314045487888251528052203195662659768556525,5620277838513471104152997434859958932336876526,29856974723799896546075090159705071,8511596057678855227540946912176032392253126235506659644073852956000948670172578140533946075683831,285803573386873259675482277098955414520,11374692315655029380834472693946390881481530367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 34512492243862191880933807559464451916976677370314518140972767807573177819834950497876266307229423818864515855843815619802583898001269661115723490764061551338869707722462034519727762041759437225555519645524482626130575300469518220742542947106753917421173500654565777389516698565471279114922609710541698505959754665418602719935704770347540505054229503045910698626115816073682192777064265107534004097725523971683321299985839126123766694229597885295519486500964207532314134445140604882297911401090099407358098160975896041962924782674762078451169956753564642054571934054544578598655820591563989298354689313145125774223592897245480503378297042272635239687517028071458015357241487805355264665422305665743476030142567554349286376245764820261428074205436528373845936610463517730496700655414519274515530065025118525806641011130269053315718582178116652562098438495555000795213406567203475006463579059935318480852610295738201410360570210369625976385802462272194273698753575262997790009661618416557765996160883660192294792893034482945366386624528308923782204065371142814490336736630000449084482038908402315784498575422238970404349578280457295119431534656951173439631611316682165126113668416316917977542740919997452673017172059730047007880898340940386633469092206939543423284879533198869429134829946607420359389269086098878581105060017698342422908290049996610818683621777927670100663312872336328985887829786953121228942537662509760563380969836764989540018918726449345772704925551527331426412987228151883194430814666585508659768287482598836691110011195063757140911885347979756511024175640727328105121959545152769141033603398248548213746332615515233884537494708720111346717696914156483705237827836139509007158072469024482990563804266605604227375242632802148401617206206553612823943436078349124541762271013589534005329400365903709373594140027317376938857267527833733169665914090318865119165732909577236362673207725998379206575727222777089851895747875817699576346440931293302408736166043961811660239318839848554927965661811450009257575646645996276948877433636136369157328032742914300244118879684450876785721675313441793898953082751648437585033708474791091440955994751320261744551149842248949148387515071878149401772893731235596202667838051524469235331582263460704136053350180235458313410187149074617089748813548528734509160790605274219401789021473019061970184555406923656965320572891146299063836046643665851348202717334806415290694999850981279269499439737841094724078193186849387171888766739855066190172637992715178774960831610624350211674991574045351065845580898225492147979780098582290970662602936274131577410214265295681531928434360938620325799965995130592411851880455199404003364393899953178025946767574456136831918005390990420726806659852429130910197930789174492146108186763443516234127487721035764561999191119868379483748199048144826661448915547975864879386807930882088987530438878540482991799845739556533390307953514708586548219418816525224393562861202821160598696728510073037)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28559851265248772599962280142052379,30505982130228837633523022038735900,133425568797,18423927198007512685368928748163803540085790091984827282761175262584051966520250270361969577171999,69145772936278731734951664150665021122499165477563439129906402159318797405495933886887861293935722345634939903011,265862476172035466043487901105787509798,4536115777825355249546074102823,54455112777958980426792,27422946905149826026989546490666026,37159692092101738334143883918810155,1898644362608628244644383012026272268745377896744797452207581214689995850349651952266151992364,484814970777868088527395885,1426203646406363384273394834478,21905774882800077508576728058010671,32291636405231357677767748917238832,23853123972658047144816119916895281,203386325559850936588295129537867521074,36835133924361464179372770690440243,3644650234838854561045811731511,3644646608061449760358647897144,4437010451524300507314308258873,4437086614293658086721343986746,3644650234838854558846250687547,42090562382721712192308020120067896026654687727616027453084891701064916243662065016782178775134124695192418229308,42090562382721712192308020120067896026654687727616027453084891701064916243662065016782178775134088661994668399677,42090562382721712192308020120067896026654687727616027453084891696680232838588170925721502026399547322137793633342,42090562382721712192308020120067896026654687727616027453084891701064916243660071174788501401324768980201266846783,3723874771756449871246443420736,29856974723800044120025480812862529,3723874771756197649870732565570,36348613619248818930112118437977155,1941288267277360368392782060613,5397655544949697129464526445638,5348137943378281918468561476679,5556111869978225804651614346312,5516497788721093635854842371145,5149915193842761513585971797067,5120233650661538181613068164172,5437269626206829298261298420813,5476883707463961467058070395982,5159816296010221388152397012048,36348613619248818894087720539561042,69726994880060750308105374590985406233487095171912686316975648145639750575718164362298906227514809427,281815159094115033715935707226313071700,2693952182761000181303219723349,3723874771756197669658719722583,34400957528725801118401359754042456,29856905399157844589160423312759897,3723869935315211555790528486490,16714646801676253789700927842098267,19983776327666737325172204517606521071232883804,571203541923958476778699514884516872306598212640300160517983504357854734524134459442994997005088084728925,30505982130228099313362727255841887,265862476172011286936547585587996531808,204715715923878000761675388690687990881,22068687872975737888951016173575266,16414829489969284127477428128339126327112670307,571203541723673017057830838658067418767246884741259469060695455166131758894872279287766964451292262702180,5308116408388396331776202835703656451886128230,1211817838318201631243655005120669351665290302215120138561348260261106896422829727905485998093575780572263,1229689590450486422709072399090121608567862441869508982971605578093746372101871075367954356133946994203752,32886730854124797821054468377034102546341315058793,1287211731688832716795413882423629771671471279035391082,10293792992105164576379236612317416925880600656088381975224950579337293892657606011142094807093545535789341803,904032306555553959089378864881746533872071292051987565,904032306555553959089378864863612351303845885512195182,3238703859062469963364216915359406154101248995622883460115173324042323795568237679,3149775534528211125278914398872733840869937647399671506932869899524246512004766832,55635704398676391730289,330041766593454182076882034,27422946905149825990960749471702131,42512980422099431470921939364715636,41945072953197184699051416328707189,45110396607160740651623356712459382,42594050639391266902549403782978679,42269294315407874408901713030388856,69726994851540752848201850330452771879256790180623318561177007799344544879266131239091433560461286522,360820133009067404302299217844913682813145966939106738063778238660840349480624052891196384893980562325046339911013884959509290108,360820133009067404302299217844913682813145966939106738063778238660840349480624052891196384893980562325046339911013900353208949885,41965017434389698994899431035885241410077246356043609283158967218520300670,37159692092102476203906832300874879,233962301564937288689874613543615077507,388070205934956382462778504,200727545039833596032168960623320177802,29856905399157844589200000361733261,30506011840789337598651277476895887,1211817838318201631243655057004571697490397452377323709993479383773824366338831322437787329970878756953235,37402674907395443577681513712721046,5279133646005376947520297606297,42090562382721712192308020120067896026654687727616027453084891701064916243660071174788501401324696900616191057052,99063209120,15386820631307650831627267996210134659967792985872937458059118840710078446163988212515530155859120,25962682755250377395092883033857201,69726994851540753759005758351963066027972894620306217607084658721531491315897394406956596984732032180,53062953329441061033007673468267678618553876596115697889029355120063396808995521822650903121778336296575359360185,1039013189845394375627268957579584470186973272672974479888250781268937513445456068926138064058,289786876145961771415217476801295686844,9101173711790894859692167258595028242119990622270225144195721714830749802115474301120766937821743691298086077,69726994851540754001794918383776164163739347251251362666506726419717825056624469167996379260885507262,244591987919657471765518364900140162239,126054474968747227834411904643914207349488576874543593589719230934750969117686182619793618682969070801,8511596051213470725138587300491955982584218969995406987224012719569789269459845166796274661432530,229281494487940585220494627899653275027723278443984742702588379402395131177996210949856468,229281494487933343797786142199010301426359846845941808486209254439310572531386091390115041,69726994851540754001765262943067317527834547248601376830108760008060292298529329515756656773161917666,2824649826625587333360740768346900105218909813675053030569340377621494119367308437618895379470409963542742779429560360166,69726994851540753759005774636329948383980367143148117014318647626999011678006695895941882499301481703,69726994851540754487595548401020974815257205678234223882943884863835606504421531671697567476674043112,69726994851540754487551057098878597045105372825417653537245697777229613748694245893993352537040854249,8511596058176785570229727742174117149106391513341127340438314957948798472150802422156163396246762,8511604211293923272271939237510693268087244120219263512156794676915235658607596445628321885166827,69726994908579253976721462745638889916691909501873233539016690146223347868734867914685458928529153260,69726994908579253976721479030005772272699382024715132946250679051690868230844169403670744443098602733,69726994851540753758961294189695936608930243362062881450469003047419885339306242694697558342950296814,8440646110385286984588085286333833747135848158120408498142793425923186605606131307518423134226677292486204655,69145772936278731734951670118908108457231195542947815999285893159788058255990819332690298838675731049511422893296,69726994851540754366089805266121677379377766518794416100819345038136122469831887055874221749571788017,69726994884134822260692826416613441871838180499313040930802785693363491247028356352282441211946573042,8511596051213470725138587300491955981780553788436681015679161804979732728623240471297238742703347,69145772936278731734951670118543858039938871342150416891756483364792606973668543172455584011849686496035446299892,69145772936278731734951670118908152921393462672366858650544136495944673911664930938666889990387990088153204628725,8511596056187006957367524741284858291042402273212642135539161053306629611475729708034728591990006,8511596056187371207784817065485655690149931683007637586821483329466864326302555752588204568583415,69726994851540753273264428358418915933036332189781786839206195363507971829099675863667549821208730872,69726994859690390544634523791370781192686330828562161767950214389587668676283189693289111725036117241,69446386386871321630911374110386689059666111130010012744211187168801972945631856906423624642318443597264477854970,9101173711790894884139085773086564811740207865209599496672090913739705938200862489359403163064440008474729723,2551166169625755658207361958948501291930228223369304167936470937819463319275417236237499289773494883605187574095218494357827859094780,492563410275735563326034488297189394201927963368986999811680583555844067728623165974929542108976956069347958370442493,60127369418428579171559035606605045713484291098692044125048672824098338373270398274389730341175118301755577834750,74556815046991010890867390653125316803471881559396873583399128446293964503028503618243221280210717022171091279103,8440646110385754243976398439908915971345139214916668241000802787828899630432502805188218409945449543896243456,69145772936278731734951666637645498052886967584691121622798255792751618330230908855419051738271511000419575897345,38014753284896273522375345358366514726468549408426064140039403706401534158142253684002041590583152009603096606260775931190530,38180622491909012236263338773442420445972819115893084650998798811022466318999124537621734142243204799831706285553918792539395,8440646110385286984588085286289363252488838573348320013361214606687570205792238928708925514131013217955192068,7339766774710052659005440597172039472943340366569590857745491265859787048589856112359173827482618815819390213,68544546035087536803249569093855293426501711343122120383125242050703355741764924086030921244669463222975696313606,74556815046991010890867390653125272339309614429977830932140885110137348847354392012266630128498457983529309543687,9101175952629596184528893994489147861363820229521671924043248302630548479925678267683568613396033992325700872,571203542124207261395920503159651894500571802757504297302130521929110106498260264372813118747053381491977,561516921119457260562031934304588734103749498995038891601495004282049613124443936396521508193662610359919666291383562,334955385490157646476317540798560300799094313966580413090441343511718872097223671443575208540370757326702455076003083,4640544229233920592755315663359393530579151234251197038828567069939583009399078587660293022195555427273749753117913750796,10275445003177511088237765321091371763356126218830547727398553216518936392549136498033325084787840048137608461,60127369418424751382499232595622650990216225286447680958269162278661137990642701586290074245943338581915982732558,69145772936278458328611072242417643412083628910878725047080477624520633736734222699522482694824469681207561526543,69145772936278731734951670118847400054349141509481582814697658193955483042270439972651179700871390290598760127760,69446386386874329200802720382864015960370714968320696561282715911692927496857651529453293747410993252738323815697,69145772936280098766654659501664420339001970164814863195959178670123484586285483120662911498765831201786549083410,69145772936278731734951670118908145510699751484130351541829456439341591750249777470629956836537314800028344229139,68544546035087536803249569590449962289175937520424998865256376299641758506447852304788827932678398851485437893908,135618056532604915489559086100969764566938574422509817033069808487075261762057653302708238269416578325,312081798542099955599102712373954767863307330668157235277444193704004750564146914848320433989408552953936985503497943266883640598,561516921119425901947990177874623405398480763720368031799274641934503399148636148588131488216106787934310102361808151,233962301564917945138891001120778919198,102285483295,26472006130879286963750872883329520629010784364118683235152494129367530901331235347744,80118163882995619818294489943280841173921739559539542799577347112114444778315811091352715583170871740109282188577,276497598014420332608055647049714867490,24989711416489013764852949767593252,2052702877929124645903210152585007542148391,281815159004974887521045105129060310313,180786691213895330036846605238414875947,1481004571746467187767210688394810408148269,2902234423838251931440130062349815307672907,2510060994916229661596928086083300108311890,676029001627697357158609266331226054042380685758633747237393467288087495457618140794159595826131342840095277259529555,82523071487756025043726656343016465259024855857998895218906809091907637014397103879760950085486166730434859343188,74556815046991010690598234182774721776739508288261111788042439527515997916868002110307484474183992770953711033685,126052639354888233484553625261946522581971615179233384061200783094958106157536663970776804034873498970,229281494487948726851998302697766615473055377117947253225087938468674068582410261600935264,42090562382721712192308020120067896026656675511447034548296190191570589421095394359523775408773605531878951066977,126052639354888233484553625261946522581971614860456351898136236994393368108461892147654462930835053922,690804753951345286863213906372758737981237019856988638525601795089467789930201847148206102261218766581204808250793316,1032623221595244408705463298145865912991511468936858434749532321077915847521286000143004019332840576621951,36997412991305459100454209546624385,1878274002845149974105131173848059942848522407369742340976462478202974561436646322430211005832,9809162813379557668365207738423880430771185112591521816049,906797336419448789477407916766317380166761721237576895273656774866773236758271382290575764061107621795082731858559912476401398789295825240932514247959748095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5385419743164831157859553967003673898698382877822363622386203152475938393127465057451226938758101236693814946176695846954825909633817548924122728973410899914983285212634213141829188224800353355759932062644358260163518152329067094931860950352580721544097549474663396021540125668051917364972455889981782808362223106773196775659895121455241021996610585681794993906362842170711860835092016937829512439640823594034610216930171025758856918612562626994303767875832902506143710389977759439434296520440087145100572412882859197676374744031410299244677492552518919966926679372151674406578661539474162972543322152755559275184920611183780504729574187020566859804781909995345393155183191255683846614071867080823122079623585235198397967175509156707244136974254821770896241667270847069106148259323764256762000164543959944025082860291030518580754809090031731654978811703461147719280791357177961149186349676669481868764209114820118462207559211665505593689700091257902213364633133137770557714753314658913883381857099776909788392614367901557306331135857350533958555473418414977641681846782465870515518304314682248721096437469125773327461889808869293976976962116955144467463492361867233699602997940198504676762829706293305615247352075200613788695982169734533714293444506879955290373000158736898789668562739607885628183636594800715404177283397881671536349650609941020688809995406082854087242957760996345231224722861644158953138453601873384780733187096841274675995754082239716651809208617015463148019268488608851981696976671569066771717877086756591502832269424796126665256636557154039585129389694050532573298702663587216609595457661000390771649992485000903700996683196883762172943062597112273136541560549296773287532145059455543897482507570045971037569119442131277176371044190788773153021639605101785028074876738113326673849865842107231164150117465540288409355775331158621032144672820092588715004340914739423600078038625909610978205599257077411720052593810316657799792623805322601012535272985361045399719401587457768501554131794439108949488192319671504533106105564723385233179828150507869102774026748188088097030277794952038826027780361681964496139294856789586764065826182509154193315470403590572058442580683754248145734259824547298336097299873455986695907330190269819013049585910715366154082868660468863169093237739476889631203643438617493133609911128866853243867065988231875280380698118514917679808799420152893725652208687898232339359286069365607352547175483830161889686551707570008371171291853889743555190188122696936914719341377731054625700918083439948371414155315928534248101967915706722210565186566142953609226507244637826520001920180099678953771522598416245581884048039674705396568934943180259025572987693104794990346611266769020977398008993551029805301167283402690944266773758746850973688753049877720772115681379803522462054607828273375933991087756133355408118674186995584896109634615698835460148987427278792829211082582455886223730289364217970102690428252137079107244143108315201687391942276615403223434112319930622893640621907406591404198367082828880434869664374516391916315374993478989050281146866330454657699756541635788183147125821435643907558511457917830468372803798062797934479440959526102594886085239894850464261359894664710354782496482771764891983348234789178797332696315358034783494746123680478530700656093262756735301920274413063705714623760548625456863907639043086282648683589545602403555909565048280191057971178115231659967622175985097358018071304883083828665706416253165661019311855157251559738217155703433129191382518986808164965697779450463763189929995850577525837712682232631615553115787599265454105242713987957)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30830530399284353119661683441016345,30830500683885788332508126117273115,30830500683885788332508122896047644,30343732759337937568186120579784221,229281494487940585220615947659655452906799280011876331040619746552296563754161177195978375,20562337986632928558477104404052649691380457129,3169272794910591327533938548431,15387285077501005064032424958733706369869581892145550768815458617479659192927477068805476431535840,27422996422752135257797150006943472,30506011840789780320482649636118304,265862475865004574750264601492279762722,877108569188086326858592593098039994441630826592665193215326002980,33752148201164298551842643976757039,198372323960349176096525222251903888948970492655081133469758195648545271621970180691230722453754141150110594799536188682364900394686048477005,4650461221668475619281163230877749781303245092408439394936067051940878143634817973497842814651904579143216448562421407580,303082807224774321836418643356385812320,103855923787075543592468197073193488692023233780086462067580769,9101173711790894859692167258461629422607384431835886203948030678441901865376967417607065747123670644483530595,74556833403941651943681071455620196219509944812198338762178616460425262303181417505897773634851249938372042530664,36997412993723310739679069849526207,30505942508893287263437985714708419,126048834611672275612690579424953504019236893746263447530752414361820220139767444877660356170534199292,30343732759337937730315707165122558,561516921119437101492220470014375583184034260287618288322005472187146159802277929464373815531759879590315369898811391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 689704601218403607998315028615214830022999160494209061245511180484351199347900431628456817214492958598690575114347914905449844744456164071609503559810961241893237262644649519847561385460655592376527280461988059937715712468133029429576021780230421736985745860143272572760008322697765530088754487543803580215210465916661066479776594498922148723133157736060628163065899209537135661745782136682464872078681287980800810492049489013162834934585941944554065585979250252218524597325647325745758937638711892264855296763717363180562916536590388659978733984009144184631872489617576642769381464623129069334868832347564009521907398342685509159086114007930400911799450997530719252042992211627717203473935154776336382264440695529566681686061532133959689494991833693727117977596932444947541934665582170665324347950757604414478020377669752919275047054514841503138492736202300345559361835382169159919592864995418880761230552408448023172523376303043587130123214155662337290929709069480833769532240267760965488782738441548142049930791153191495106535289938125215444967816122675918972800875525004653504006845283826016887247325472036297630914496900152732241305663784146773596938325763129098761058748666369446187790369042391446941372999502032550335454049018940739738503907380421236021300394574973367300250117945101968477585464662248253674019110050739586009034063677878040509899625103699763526717128369931836818219683626695897777157497658629516053395811382900333275303028670506799778214315095009082804760209234169467443121787504391151959236643480902988666574891068919638037045058786324918487075517473473931780435304017876875901208930540716765619812891324150226419012753288092067262823941686357433302620646944422903646589993913533832526884398063813876858578256097481224682109861471891684043175084725440954979466046015464312716328080240167122710430139832453993645481636947639901540536873645952522860383014682548640063951399102531833960908488822775499220019477657791345225947176783685973947418765545903100635249262866249743821681913976747173012126504259988487480147701282269801175929535661839109606178058072310123470573237864718322427728390200899276530867837024956502731039619737876967188242933490008512098568013120396804064522470718651474397065759935479432623605816096226433646477540711772309829844216417565140356851016366429567629812023546014131965013788901329969917987867265961808861895331621408905184224047003295266204790706952689247802767567458927015994929261999113420733821103993332634949797224348858155706685187262953024999393630988434738204732485677377980076071116622452221090173231211584564539827987607879376472117969683558693331649860214707243670566234153282825300050686336969273402091446159806907490850090001590813248653537143102144661620668447091316859133371472743219318852874556352554094617680886215496761144112676405236285510757946039530099296858544629090425677370059917765)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [395289707478386692770119820951905209438113617804914350438980183739313624887794104159741951931809801184512763509186561,4437085405367838472092169281539,29856974723800044570458016686972945,9101173711790894859692167258639492404387120041312876402439057871446405476227080277711918650080782333079822386,29856905399157844156814854253355227,329669233399483758415451884721966326025,25962752021863252519119547878777099,2069001871613459173593639282693170227159308,33752148195119669453769498103226637,285803329829580036330056983029484069140,5239113378660911505415688724757,107066489577455947733575308234805715739897082639289666769101078,2824649826625587333360740768346900105218909813675053030569340377621494119367709851032468930686957606471650449936668008727,25962722369331634455210688206872856,10142324025361441522929803233075483,150883037255315317555635079811276480800,138253991913213185178547718289151762722,16588313339013466294998831067514264137887069629320680097811006064102170651498165842673257220940071,9926833213546953464803976063933470951049305062649422527486534168427770749026436115427844037666118438952902953,3644646608061215570974169538859,571203541823821860264391622153805004488997981133962788466496979310421600507213820754858781414765965189420,4679299417081505885355381186939036559071237702502136283755957410563706121861311316562781488131728374774210861,4679299417081505885361349430026371291101303086879005663246957879824556616746757119000326228140432251257200942,4679299417081505885361349065775953998777102289479898133837162884373274294470596884285499402095878775280607535,4679299417081505885361349430070835453368432505921656921490294036440212290858363095591477940399470893038936368,310051034605987395220909536864284768706114023552918779629723654011716094241663040722836157686471755587660010727208275171633897777,571203542291081248577545197236029213780054777393705646475858885023446426878711490550134500187017375228210,4679299417081505885357868167415966946873344830184629175609590843384630856836279847753225823920383159410204979,4035079456979082640215146482179936335280137979894031172097978123201162054351299053661990299523130866601914821932828696884,4660468099328200763586421418424169412716875532350715619024873451754848911691322788890283453969600960121884102350887559477,571203541823821860264391577683310357479413209045478006887677743694021786614835011257238685750691434176822,563979546506720717335901166481568892961137761186039210976038655606813587567066060149028020307761412361240979383099703,4679299416808099544763472939561326143534671017788053457831422612400037360150123951184182376879063947395834168,4679299417081505885361349369317968409047269620645821075011992047249342896367397079881188423799673338594435385,4679299418448537588350732186338253061875924953926202336532468215250886911410545091612986318240584526383391034,4679299417081505885361349430063424759657244269414548206810237433358050875704895058658324089724182768178536763,33752148236223147374716684792766780,269415041646639487052476478322663701749358368716333374,16458891953818143569227199245614054489710502213,120541454663,446097317110909466358948169,13462141313365143617471599815054015888952075427297774674250,159524560245330698737975467878552215884,2373971310124390039708249346681830655828302,4679299414620748675214311196528994041833424918192291580968278352794428601557823076602598759189853628713247055,4679299417081505885355381186976090027627178885037678827319236964097200380819449256220779349715478891695546705,467937156403009172342026432468904089821007071699966034800756251602173291865290101934522192633381702600480871743070548,172635677642851757832188820754354793638983117717509038917307376840004169260643988077366529574601000861503077497223231765173346645,24989711411647997950219589423767896,9101175952629596184528893994489156908393787485689982534719144762948376367317754475735717490197987323604476249,29856945022911246256150563133104475,568904797281274504812975885376422200872565543182745309548107119908870104556306657501647430234349245850471302734913884,68544546035086169671385519760025112033478045807342704948157378287020213674155999831240479536566801347908890370397,2357312293725581489278889861473,5159885217327400907133173539170,40567315194272303165123300609859939,29856945022911246148009197032612197,40288013329350044787046,1898644362608650476725516576735793594374499564823105280044637017678291426205781471587042861415,2308629783948037376709519607059730924839273,17201266128686773403024485774696811,69726994851540754426805611604881321749855845676883374916502927208160041902514297679492486607960908141,170161873499202369722513895444304896366,153389468671462411465957978617736016699743852260115706581066837521711582987514796501413666892216017270,464243218322077031391608141127156533597003161528228882107889697196743637987930562930523896096469498620457398508298618,170161873895343182293835583412025958779,5013510074847950332336246410714298280276114365827685870983899317946026829911197498580022240411037227078283054936175518080,18824324472458768444223765541560710,281815158995071367797147947480680505735,1256566527356620074729127760836492454952819472350895898616539520210465285439335445518443505397209006088587,5138008103359584007850100112312975589191246060500003351206651818933049418253012045072432264284488519624270220,289791419692923541869961864077250273678,69726994851540752848201850330452771879257392782389915682530336035129172815242077065214102107774525839,16414829489969284058152785928357830932761715089,3733735970368301969457898135955,281812644075325389539402783025867792789,9101173711790894859692167258595037289149957878438535754871618175148577689507550509172915814623697022576861590,36348603698803543172465110799098264,3060325610301572770359120306586,18824324433768419273541641257099678,2983752661134004439703472112055684128186784,126832664776049120658810183032903683284861879782851226300142068182839660864353531373822372,203386325648982618826492602999812235686,281815159173334733749390673818695246248,1414231471084906992175487026357739490978697386669275365167225278964804809213425206621549162004372755129731043880984828023153038041519,42269215117471162128203851665416624,16714488301824730090027308998468018,134831242885678234715287371766528706132179909976504,3723878398533656491556548157881,37970849813664483375029323817427387,163707095507465858256234090525961858784857899147711,40242826342711010456573848172536256,37484250250169572950358640015122885,2824649826625587333360740768346900105218909813675053030569340377621527045538409434928590143800291590831042879253660148166,551692726421519153842651343129934433936995248451892531955780397679281155065957254689165932773955892165095351894942164,561516921119439341236962647821073181945065916455179773107367930146059003569265356161413348296587390207360307495543254,140908309877202263239162749585537901015,48253138119920250582290017206043116386488478735951458793820823210000458751432351593478442204674230631905366221279,107677697782156332955455546982673157297491663838976164132889057,204715715834702797636837746145348461026,47371563053654512607715,3179279078495198955583523267046,350926332983410195683655685715863609832,26044713632156326664020482336891371,29856945022911246148011396324303340,1481004574261951502112378699079318522700269,1685199085051895914015898220603048354278323534860921597487499572257265,203391599669690787708135267567518458355,523346227616679949755325153994914672634203941901333939418214606415494443369372208245377957239407895669219140091093495,523346227616679949755325153994915097726425649779828616267221748279705311709853483115798176018795523480776343350780410,69726994908579253976662177195949384024635041010429213407070485511673225293516984004274451676527698427,571203542291081248576816555595550175710466745785745814399413991274355207583231766940843289437780045832700,571203542291081248577484481422453448558352037100231073993183288432612731276269547208129580054622452687357,571203542291081248576816555589217353929810256961772393892590339525353369317717759539393179248363846083070,374189365104777905589210038617256006048644514963366399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15758943907203576866348237900233500533765464973057095688469291069458073913098464018579084554368249962982971817182847499278237020748984492701325420230062321233328809261175184823701541141892692070971563352399631575197234625318405765298160624205460045245261280770936223923736927949146674989040588202982856252106443760353711369726920137513015653604275769491275162623605952087516012779363867563441257567012696969656854281149036242687983363237749991679405529083643192928593760219779413831981012197599303100409184004714050992500449145399064994646932503333901917341345688633841406998515094626229911574549432753620584685597895068640536412885222225367854207801723047366639923457416472859811471864649163985888276666696639805187624108767205165621674827376510592695818217704467015738957607695897695777786582871353896198000473826096183321407204041967652135773309103952039334199613329213459078427265617245927992284103777465282483893485264010053224187316604341897091160115904555669335407164551940158603362184358544933036884042999693673208847379565311487415600505365462019314015613243958792393958242946880726135394961742108848118606985545937047221738062151229602394311036168202673297524288313526159449858434774843212550957667568997271292103010942200558618982438893186667119238591582811854617138008088635839983672478680571325727107786475091214306860377937308456086907724702625880108562618813364451875633755539348197689487941976171418017767149431177558117738088924208256833120775397712458192070514282579320569310048506929653499835059536652403047270631138070648206671440348156270975618228959596551845673148881407218666872696116086717290231271329716880059733519756387203863331432564878684525213104058629610339757757469599011263605317463019848313333071610822694715885052095972028681336391451680383784524048533617828573958712987462034551414735040683303751029005494092176479715997480197210137825430875457019981561829065210384477783027163541084016170922860734083707164251790721782612343242563704768277536430415307200346371136616243292358033989845011674011245628430584596568751014754360336728235100993684082654589814341948358072471257375358081357326011607078401069450014660500484776585363472401396930833018013319922513454573595182923624266299491904062395717808085880513160867857066745019292237945802317622747178852709348056713804433954061591153653119332631570777948555250671268732346080277500671447658100245199782407319806705232315726749092495901132929211376643328522764431641811451705558459435711531852559873354813505869438574221517273290041275407284985737283504502427310711812464532415001432839749207789596893004743607836622436564502103268748312976745034699880867173778316128404711543925024334160589694849866482925765894260928220133961439318631258339085190708755669449522831654893109571329463305842512148567231580988761386557157488495734166374309001431578494487576971429019878491019595131906679605947001818595244632279133634961616585520146845490033711058574753704513716228957000149816861974563212467286756163847693290400381155614027515913252293587211022367855991085359183647340149699049229664028895035707659647756843092168395645612022079792410621195660106295858841881934136783441759782746847513395480180533843194730611456912977117328540794369815042350394393547345570372930432597800104915286312821071573572302814182776571493059706122786)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [172635677582330275863533317156153126374046155901544722725013970774320203754371768217567297413750024406735502501336801288560681475,18418567331989838239479334831399430,37765394689201061686731436988171649434159656824185608484684666577392535255223004698974144884872086538108919174170669175906826,348932491296809660466281005539713425932,1121690321708839294546103898180257215160848,281815158995067740428888890052562919953,15578613941691196005921510479274515,201349228237962639377797963706859200430502043554992367459538715043616661680909291220820983384534052547087424230633927800014339612534993166871,18423927198007512685368929079488084561882816251144819214125101400403661072861312710290309716910616,25962722379003040868005932969009689,134831242885678234715287371766528832235170915525146,159517501897453097896885473851262935579,25962752094407951443180841907823135,388068877769407265973051937,11539275335884489949189351672758004163213753745316987042605551973063213357967331813558704634773027449231689798630841466444623654665195991542026838566,63734730825566726352531915317943326748512620080762905975004411434713169271082514640389994656297195951654254518824,2384865665455705638777196571651044416365097,85373635227433800193111954100775342510554771962447366069527085,571203541823821857280330764645478671528558909033048227910306289282754486513921499714608123334008633565742,425724117834260022108112708537623373795293437425957178611268240047039327241582316165635684618135974908032330552426582164188958726527863333463825475899341989526299058741,200934070012575505084460967648674429836808899673334614247641406989543304101827737449407030,25962682755250377268992095346795064,1592496034482283723989679660303898511427812724248224313,2308629781919687463113195265973909365989960,21073691100040983667572120542722433645407908324425031211864940722048312319204255530960305561817697843761915065164520912691796,2572472058110471639107924870937797075855457559133914942854607021734413124902863223994177924996857837065964235357933380219,117294695244824059023558765582905348122254715757181,2308629781919707270153823796044928323428990,205712778838913311648423129355998101982504283548446366685403914879,4679299415987880522960393537042751414013777840134383198021098621667273603467354945375464077904823365245444737,7358114763638140117319162777901220590550960154495810089762876387509401742501183263929124796087700068782678660,26123742508572972950150,44541984052677983956524303715148423,571203541723677090632460248980230548664033138833470933084771813376863305189477756513743604161906540913288,21073691118512177469747371342761739158729126967510691507008787325400731693482136814184285896265841197114757534367490269880969,3327632183596728801449519431846078467332560343846095413297476748560401079131710093,1211817838318201631243655057004572691341871390218509100598323551665489519298523314973451273374366984053390,38332820804573173180710063900657490734415872208734297017116417020370457089133929226094868266899155584783980012175,233962301564951799341646976434484290193,180786690877116401986188172019386983079,1128507268266659985069424038449889993889724211835478716,1922030465241947428270996558686263389496009,35421207493800379327179,9024147946091566040087064129946553873002416755017502991073,9024147946090807727622075473780297745745379743803032249059,38332820804573172913703533281727469127238925273239154394648405505809875390369095980720626455226550758385576420136,1110983119115099467690468077812353939766803589579351616768245645297705047729995940775282055393785063514921,38332820804573172913683153969538755211383628746431592933505500011464622056473059139333347310472174043650154669009,127616029919377287749315835185279181778,2703769857682865580741826782166,1742328805202746953412854747379140766770136,30830500683886526202271074499339225,21073691100040983667612441143269425986710426263356156381584186807561640935677179699444512883177063676546665743696882936423423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 181142314823098131151408944564458530664467622953577036965271309088245701626694775806829096838803424822823645383844047884886840789751513976429040722924073425514715174297634562872606132569226282451442718638407178534754092612288810855956979689198102613286941976318900537127297236704443702663062591221148128983728195053218371476361809484558380687305617877660624222524795377117683352004006710893620634394837781157914942459751260049969125679434762410076002643539875413469197862278524559997330104347716563485843925194148351568494408607340608466678879539399907206676741436378264762929237609022672702016018446462992131542174831425175083726258872852249349118094612660499306799599363349718812824893056842494332299131761682800498865275041998443094115735013740172871029842582532679775407376395967432959021368891338541599681108175792869437019030132383369141125591788092506431566589967255405874138236034269223036415763475900437878625072311509268131698407538208776067937908113767015952230138407469680901801685588217460876439118940703016801171329243742392782400588451585594145862143159940002897460341006343892908073215773265892599812760814388440408773876887953947139576995643448868084144284410943792153389545797541046467748358425252465056659641079918245388302934711325320704640160774217021341152593670677304099195224352870741034760650651521861519695623356455884103845725133147539978524432713486049204755030803033458468895764674366954016008763906313692384064208975372520803331993915180131844872743330285369741459762620517230222327088567555415017641141581573664538812463926932352049417536506427733011268327527881844476278634801330280665194735958733187259162014997459497136561743319994974025137397252865782605206652689064626131863296245035997399656034120654909498582381478194226778710782543984880899486899122125063294153500795101910706587624998866439279032002210046333998911867243946994880582229941164820348210503862076420067838568536286022392519088127759333277163204258925963420248753109175260220769645713227411089275088157387760121659160394757408955672716975501454030375890213389611950330300545597900778874218886704982686971076260582299867235909808883062286099782328792417249442585232700975336741294975911691137076191236438123928854116236570265580945442812026090185826005981891362736582004223123466377308584997985221150853117692740725280035512498833866535952330260051478287495917373018484167382703148347107622033969891250524866692119593804128728928683168283113554770838962345738433787426255514647682609810839155214982446922387282526765344868288226063093732946937212825333125820178500779277654235971753943186185361429632358833187729223536274988631665862924104471992642172527617739710682287986908247321549124606874594069580190673032027472085621664473199870825865452000598627062795461555334239461102530601924989496040165090554229607598219645989034679237931385932628077510987826557822408829152854430416117198451891781976602079902542318706636204157608701637020447829574025646114348210500788119718580686031530980738688237851139476266725101133151163805594)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [249904843351555391124128105038241080370,5159885216146521040646447735859,312388539099347892855931011526531163283,16458891953818143569227199245740157480716051604,4679299414620748646689838131047211329514603118460887809265808106868169217064807663930656760356874665913853077,4679299414620748601866094226319462438996728049986888733742693037043770041221375237978681668320981878871008406,28559851261625537006045940329489559,9991414488785381249325662952131198711021708444,571203542124207261396649011404930254090403108081081637519493672881299943867291387604812684534490694001825,81324305640115875454015576422310171779418137907479208884506201176768358315103593304088433109206869243172134069418,1159820562973945911116743066652889692382382,52175931991789437777518785145582128818547223001338107312131355637468047780074300763206522882347036143557708070373858125521865988204352528782258795029690,233962301564917944548577174166419580093,233962301564946960096413498573700244670,1434208612859531165265963044994771929979282520007476120939029108162634237112564829601837196492,25111423198109535113332885581654124277511383157483258131883215,2595534300102185014593821761542229409939924060762795163548177166475162045708036099993122751388088862236098955210233054900014588994773,1496748683559338275923789573420080080966150396565923032,2783179368958860153447034430683,4679299418448537588341281223386868564055613727409382180338656786694329061124962863584361787843886000453559535,949721497678260896390120666736648331863810701665897893399077805622644778797792154343596820908944685016327,13612473132255451518762839157568723131434426617676495513725720591035978535485068322852522176294553001367179018876252753492153076722287616726650692874,139937897583502516844676769734520960531220385224728571214448349629555338694584644682555661196811086064725062536538149873071886180983339328786,24895640538595290380322124841814844530294240625911970967857618679529285362441993163468766249422018763166461957521088521818557887180547349,1306811905006233936839289334116204346877209,35421459800942292018462,9991855502709658122604060692236864115295429924,11585384212481979188521294394324362054522286070871114223023409894598775220311200992529367799979644427303429873838476584765478474375865639,45110396656728470197317215730115882,373574903601266207319237931,18824324472457735318339504377701677,250574081778457597195904783995239507246,3169277632975053034082530239791,3169281252668854067275066942769,9101175952629596184531380792922387233495559792505857085658660620932613934265775087078477529219651193519842610,1110983119115099470177266511042679041539110405453902556284103629535271995750607283535321077057654978880819,2009142084206316353665429595411869469877556,9101173711790894859692167258639492404276692099764227381840101777649973068987862534157192465198181945499034933,28559851265248772581945684219929910,2069001871613459173593639282677774916887864,3723869935167637605399876248889,8367254154673604696214052705081190433774175513591638787601899497569333850332678651448564982940292677544027450,281815159173333524528423154010167715131,69726994851540753576821264156221941621697528627038543750989858564437651848431367669495916057695888700,16458891953818143886143477998843851591206937917,14318200103127936892524263376819500503204472126,234622859526604910677611884605256770879,265862475855098636584342330034737358144,48253138119920250582290017206043116386488478735951458793820823210365432725560803730437247573086329977372256871745,19983776307063703390506008487597511636887545154,136925088099223546697522448507526456643,1219691643706588112381437673259745670079812,1229689590450486424202438453469671123615359726384080104197739650998899782985173514173872975477949720700229,44785779060609656085343989492360518,2572472060365256038787520915864470111481685089517225330236298182087061297986774834662199125403313349961198826779039606089,1211817838318201631243837352665506701093308523823187311086630889031983697701749520457061487584463377671499,147926982216577347563922736450753502361067682238915582812126555904787729718487325059598140619313390924,1101580559825538052688241634982946502166177450197296462,5738351814048855271098763283863948781510223906521364047183,13462141313365143617471599815054015888952075427289453176145,522114914923065021641474643493349014003100993922259187828128647345468625373356186982674274938914645664393440965961044,8511596051213470725138587300491955979771685049737006939244541759848575644399223473163955104490841,2060145019191591904061881328986,247185130998692904338209708593945339428077570362843575837026291485765408461196798859683163,74707121772288535850296947565568624790633004821291050097806986945631766396545771386888934109884124100514489148764,562748233813063229422739699306661627205605160777390572240978166039000772326986133356359247835191084858380882490271069,63885037550864251679116840087269909390432818576639235384182327351330856870005035695737256125927637152959335343454,134470283181839674740574602659010215273245878822239,314022468122810099664065247773221089483014799596084474328636146579996390724586153254670612098996112238000767913534816,38332820804573172913609815700915412245027088483043806159745954508690626430049389784163051036116510305341199721825,314022468031063432508291610221899057111261908853094860060638859335193611714964601112756189637700841924033750818202978,3000337306230703583028882201118159026936780407574858511478334762659675505337041370412295292787389237829286126294231302270056149394787,87588520700018228645897998331171190035591585080974305145955684,67345303518251849834308025283990858215284385444873276140344027328257445710755898446375593366025212717609329632613,5986814230744883399616938639482462071829789865187460603698494047830024089273244594997043325555383610301379837709822552971918106374936980610029720840444269667686,38332820804573172546523715523058314050186440976148454429266733800328360539035677510486587198590734677851261478302,38332820804573172546487043902009036300261196185492592506820141364212533767325949005095128310744970596531489056240,16459071642186876387295521959653350634409797105,1660158239834963735585652178504099195978825362164495599372613817515992625954530806,314022468122810099663998449282521510865347623529161416154537027283780416657387136732711846057724891700299574282397181,99758682402570276180049830025785686645650200274431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 92018402860798311376523005404788980037865237275289962444172248498853983260806952986025051502071282804059236384792968227533206799690564826460993255458575989116817833955284322163510492931384488486485747541291111063555924003989971678239898695881370783687948589869086048013333485071660276457437489565143765822948880842837693436941890271515295539633653106702597565838100175788813042536850600277804465977294064526754110696836834011850204093349345748400979866987959401628469263489323856563481276127660801607275231455661446876308951149213809505865716940501038617973862277203083861088003772366327810515340060751564958432646612070166691562202133259648906439875035969032560417594356386774535972688065956952573929933747391488397727518334997674908586521291898340895632023254225047112527897497278668150669806392322166042163215494247763228603478119489063963062701590569983152788630747042051984140372459711151969969952515881243814414331469700210016930052528651719005444919774978053137020786120197999318826300303030686556165829238074436621322628617568852353703528221487696388337442714612592174228958224380327097780154029517771980998562896345545537754385280678278350684076957177349325234896727553378264003714850647217717722828972539186436659443960402502004265292071834460327434525095532752891112025011886254577769289834083280116358841156847711614399970005425071651064894418182375267488036503243132454905621828104225506315198763152988126982642307889762161155399508049184211293885289649584826208025446354084223469468536476176363996696406459263152815632449001780395427897190865260992666011224126899385136979124014270431958079042529672056550950291320675757327493058579433000647752591656636543319225467479771961712562790808849484012154735718317734146672334158760022644305212896077468188771690908173465003947534278248636596965335328707443311014462865252632911009667880344844978003265594591788074135825092548141452026949133664963077756653507393018097906494727495037965838607492187466256582556225791701343844422736423225482707812323309994922210759725480481470170968593594467504311559026445006369843766801224782891081063476902965631776446892737949208868099008867502823484117687656682319128962888740446728551430729633553776858124773947234476042900914056567581000008333266945805202750349386553842534422946132454852179095966086020470450576300363250892821165239612928346778642094070320637563317169134210009144208199091856226204753506713112192560307851392214987086547185867539252620305121380194585559057151181132108763115558755247744408792706612848356471210498223502458639939292069500761206703836327671436784632056569253722176442036582474186071099649541205372399356956947334771567055543408560573052442135028251672345862557218051708860750786415881419052160814928988016366641129268154579344630627683455343593788413132946123582754769892464739921619861992060377560146362532963111500457437326415426995270774927559301176103611940539261212625462758779429782742048447656245748877743834997088509386703553646512890694663831530438943041043183515544258084074386787413900159639465095816412810592622564043804939453030699942237681385356796285285108516281972714084565745366087821448538815961603664264661310638822399330936750811834916769603571100862800445845799592)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2896565264570584359434665211514711220233987,14604483842678171126063670352783120,4679299414620748601866094226319462438996728049986888733742693037043770035239524570033056470715349565307987874,159522937622851845069989492104033249188,38332820804573172713434369351953434986850343793036082189501951040528424873937908406000248018537122478997459019753,314022468269594011087363026025614048105392018001815369343167273397661550001680816166067377968274286776210673201424380,21073691101272747501614969805969742801166256174281418365475843767489004765270591307550442077703943402279941563537728471148543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1012067555304948851830519903219727208944813773748379654565052246237354307161743866992042303139916550094460986589168073006141580455143589340362035385021900582623326489667010765587298721908283958037847081958902024191900097011016521425575543992986125004935382348327927056816005617101163040712913760477736743615386437318270567881832147754058729844523219694312189699485831772084440566838472643568985567413457840985198656147022977722955757792616623099910119644940501808160789554641614098503177056677057336934103159534258983926710922711295240294554521395214909074024029584402820648493628185108936969868352405914123553858086771932426808539196066516892171707155036880947052353875792598516982754863793910234179086395158563057546904580526505878812638658590665521304600462721279580557146330674519275782389449096344871283116335538014524102989511561260530282533610629141435615774006349349629539336795306931670056349265312211525428468605492037426575911353277408046047404446008521961331354885444915571514298285724716612013573050111881252700963958467436086741257317779679421545238938239262939257857038158313464377120441318802441513128476018395054496200201495332189991087668298143901975700551673187757261655279291418353963681029721676401447678115358237145719856938727362450079688062746302202441412865982374175195722650551636366584856825575903230400848799546064464105093851523956942094687081597613755471024015626831654314007321586041701115809497275960119791204268917602190038542435738722766646832908903317431759507031508611599343901214840672783241357688876153630055375625753807721823204525521533579088480267101074417537601479068778927331625068573069912909680815079664752627231369362294993288281201516317483491808447684430320602025205572013539618323338994497519355852857643526288383732919142756671904981979472100730593946928645456351249388967290410740644150425977320315580511012648827072838270213463456900972534544426966984196000354521457158410694087336615358449649110367195850459497900178115786606795254248770649361142028544360634005092479151733544149778289687807548427723442870956995717134725372782559373753199074173432360748514084085349662555986591201066643601831581356483453283906098748663780543793998243466001386837902342354036255644741005452528072467230008820490866116813186374336530644247110994106557851432547156847684642795637146571072388705802123476499701841842431670670134525643053310933786717864827758861546644348028317788613228083262570651041493075451462139346840404246832787319350002800793943637454419619185411216383477880373786491682892914641248932592910571908397260879561164922180708581378465018464209106208725532943459250920839595577038860141896762821809189175667459107086852714990963621631549618790925963188686257567788080844778750585612800458441537334260748135726035021542461403700656)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299414620748601866094226319462438996728049986888733742693037623600313394280884398936408820119456291334244,4679299414620748622245406415033378294293254857548349876648187382876934209431122271678081163196834191713085763,63734730825566726352531915317882581292162010106114137247774533474711643676168242932673597732879672138404919880008,4679299414620748601870570742560829351829399533221246878572599340860395573612753602342229730090354329499314535,571203541823821860264330869274999444929605817357673328025122308424837493796864223629692265455871420639629,7780118508980146389234718209070040165686708786038348986846532043034065902776520293738028299188140486382692820,4204692655772049865702424947786973620822354032113769040100131039631559088752952125612778779200233011017622570787020003500118161037973715537006938764689310677117649410959871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5769038784299254374299129412368394852076990605081332326852483707554469198254786297649125859628645168215403344660762949369671780731225722167537345062827410530262010924809419477702600115462376934239756931569078892281141340875819062651176768906783523335394875512623421614225304556127969744847294002329915560441747211357311582498223348925467999717134090069265968132898051823472634754937656868925457200496869779730914605886111815832274409946601033276085361344331238198352073666665625529779494468860585813958000167018565511324139738895411958473363232593739158905184673567619533334567548781341600506118005556388452663264097289672144144336281472188529630524045503447591897128434013346055020530604047795953098962229118754876219957443690895621811982338679446574961747920266495758606147392651064564076548508995025953572668877227004288980291225625118118338105658291273347327921316599302875751270679457912269511201117339093914438443907434280969570676236967100682860037028774364719751073069586807986761780790156299289434457373473298298476809763657292199633525457407700220809705060882992315916962881417150302489874563950657498611791364764484331780270946928258404336270564229647431955881236730961952550399741208459841332713809932416659391255866572802668515075974838211300412633421807082197240782568232258439110469947257360743203595016292302530557048514847900295489114852594005274161812767728962670895013570364122883158975381626226958027225904383602724495724770501269847756355875904637982510375770917057594987082556361815210676312789724909669603504208834759786884086723481913895377086260819669329016258806404796814813711597456562084106831564272261152436604725652208883025905254127674400261394388121726245658423045508267355134700756418259948283537952716824987759022380342555113354112951976992125398886814975127020794201208109315455424437496752295087379792685835001098458117697113726832184374700641186386671959787356987106303101755673217854212146097134505078415537106749473289945799520209495676414545432287734663387833548099822368671403930470202458904309215913785525734366890578992707823187195751731738361398088818839368417989359510238821283599101443874713906120715032164534776903145750595021408588783753799823292311922841115191706056482130135630493530225759607834089285319267893034874950583012859658307637259026288775517755791109802404265997215107906724652554256642308979131675951146762983006716196280145987953699512768174069471167810017544508490883196810982606442827913294282317113501404740037635340509587130014263412354904100396930066015232029733889867457088618281502992390586452074022358309437948896372263237327633295315996444571827402332306787185125996788434651223073875625579912703498869198366694302719022577494803133873849302860964675268452678827082463525202287428789)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203541823821850813732205361262504760342779539415128630699833623507084379824764525367038594157589408272,132938378182530959275584872833445014034,25800473008111846123168991139441171,172635677582330275863533317156153059583701611421045872067119938502564895332074234681980236741647650384739210876671541292837218836,285804709508811731431063030512051759637,20690444829461180379097427991800342,169495393450287224308704798802158299673,2824649826625587333360740768346900105218909813675053030569340377621494119367308383170392953044166182706168322972417370656,44217762628805878349397486129556001,223313615651023145514859216925013849385562070065204191915554650056152583065970867927525926,15253321441562897515761163289209816605272417376018946171513876490249451659249376100179188770941482,343615579006593158382684746884321716779,154206026214182859140728755763786557999,14185327923602442452323430996609878415690418713063931042163513801114416665577848981242121945360945,303081428020920063711476432574995507762,2911754666534079754208972745267,4679299416808099544759991676906457637039583342051025711950719419344455926128040703345930260399976213767105077,4679299418448704474562117383381133780491051905522228105421302153511976366531103050206483276391233737877203510,4679299418448704474562118597549191421571721230185919870120618805016250774118952909320308880349064133343291959,200727544861498903604052904536343161401,319544542046146380271431269048183384183330233323432523810673370573254089388868233115236664339144256367799492417153408309806606906,2559086912301887650048164632692562303068731,571203542291101620429946028936566996694741166429163184973270118910362076363035078507887619926838032312892,14604573000963122890918333606111811,247185130998685664019659313681468573385803848871030477000119738474352456449577840064866884,11585384212481979188521294394324400130182903093542693699542179558151503288284653981571461099794360811765239936574548059682864091696835142,289788985546274739647263435732494723656,2572472060365311082754304677552223304382066119454518028978944742615787655078589875004268108293796188682874754359472794186,289791501119667565757524818067067644492,137394892148245466316869732586806952464659808135758,30830500677841159234443774994197072,2978036810526817799306491462384834145114716140462541186207116335286078087495195176019686140202146944350346197623658518803743183579733,215531302575405601540784089257597281338668368332434006,285804709479109633116561196507926571607,671103750853148047257074386318708102316745718349825566403899930612556780236180989467732812544270728384994448760744536,6899415040439958928767210559904978359723007972181243254288006246750716462444803072086402081966511941698562649,87498540587371690445625227672005346570106548920778234463970068798157968543604928304474345565447105136,1412935948984829909740118746747553524223932918770444972,233962301535226727747097546726480325310,69726994851540752180342721479390192829866480911123589434835349205558889418104307495129493633404873409,467937156403020371065737341862803256559319709816590461400424543828515720390229034253529942345735999397676763542825667,4679299418448537588347250195049148437232175270176052067695270153536859408612423734967335327145849546954877636,492563410275735563326268111879243243742185395408235272514535760121607182346926267194946620189086378765406795318012613,6228353280430229548010373537948634637496832002826939568554638815013578,68544546035087536803249569590449947467788515143951984648390974545474241283493417074706275404548744272199282698956,249905248999747461205607145830131411661,16950243382032016258489582540312572082906770129,3211666673355196745085684786210872366706305747,45367538330288920574716538691165539063765787197044506059186195696501190896533884990680205266738875049927693029844055117376213,38332820824731696212880177018060141498871180293165836069571679001439256128534059529538346800787507499891586869974,16950308711590272831140363584301844052973497048,291121621422635216531779983057375406810,13738239137268529531071750836051649342720486112,8511596057679037382413178837744617186882351826859362232283771031936435035473034893922963704523491,27423036036831769076487460338379493,200728275761249002707384825279825783529,4313802109407110989300474309387511879446453246791242030612363918551786,25962752060549764190503218990459628,171941015461020505753979949370894308271544784371710113484879141601302433854470999443095345840592587958858530938642694524736204713574940125935,447606166437974528901801482594923707482724822594568421091072649971,571203542324484567502267599222941428722805950375948977664775406748337387460896701252136117439746966563572,25963197756447100751516811624721143,281811183622982011441178835392545434360,10544838512208173093143353877486380855474323731895815514874,289786876145964189709578563828674341627,289791501060241607873256039778228808445,244591987919657472651088220818773551870,265862394982954168886102676221156928255,308697191981904965789642563716468822338979353961475818226348873707502658876023519684714368738857985065243394368189310917991836417,22068687892321207279888501615799043,2341312177781236247344510581603462275345157,571203542257706451140005959932189475250371395333784441545098114891229331471970541768050376239274740788067,571203542257706451140005959932189475250371395333784441545098114820449268220657527201317369003636569517049,8564466252539221469671730189046967491653053439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 591354853380550503781305551817701849825793332063860304536930083093254067064310648895692739281670747932667364586436115696314534891452209691717427923929402701026575400885419013217556434424919454234611890688041142811079969354483480106244878577036368963789075659303284494487346360871080081924498962161190037723081563374333469612139796522144798199793128118759107577476243371409900448532692924577113282266950032813700836617258368945324733151301620217842021342861152181889767823582776589916118988608448718989781546124594409674904806842779128834818719281182224777714200816095954828670210925411276160072081071278572505357519778189229656602180968823773241851241805114259118091898585665559491278100461815755183160584821808679165379462351562565479995907746559924461973695137663864721607414141585964378837863037052655455296217551875596863249599043808238170695096280925245494729681850178794551437150096587899339229853161894014033795339031069679144202223102426188486201429535895119615749125369076240251002533076067172502365814407427314014901873434508910295695910986411801792602863081861751818633348893763965757345833132838835740926271490077433364480042183991158820568361946537819005666170869723240614215582270051633171374584968453599060819620874974044741115916601026535855332063537109394892654405796519236106276964118143898901735586458639047591746557621743471517583385795591812997329029083431302649804474592088881368862487789427086617494453436085503866620228419727118981940416004130707371209785038457956764634155610549541039978208433246623957562653522819796655652485336830515472924486666631273162374220064691284181913372852465663552036057058745250154201876478348944804107349358850652147900531057491211143682180254883992106413767607471961171688447023306489156315809317298511697221873124137620981422518025916866627936138209236472261073938556305418876271822727359421386499468861502090749640915499598079666785439172698535962277647447478310245681069615181059945307281950344497363808678502390158860668252885900073663138870646610949737025711210656253476155221156297202833919754673518475518313024885102935933824523246333134690696435699892674383063734926721108702175314989617591694480251804109993932994132532643008344526584664816865861559363586440466601974580237318882915165277154098651180344794754622424602482806357814790618482471986192026592307993672048068590126627551794834331261548317936428291609184276099772890995839957860791010988844247612849180045181086038309730681420056014442694683385666010277366242403775494552660411129952875108248982922368700567819402072795040833639288469720134088310074113218740968158431584439664938040960341226990142601784730497447573700421144707198821535428887065825954962087297384076316953617652167041415754839425244980757742742870795081836095372565200918421752499652410894500429906992637797724859342227609633156371645758775529900107052683160167606033532407238440546658906439795849431481532920581314016736722930561878392605324561301598691709302089817652953572114740566352956036003744743829961929523766400118721471633141221721251347398108961246989091980104271482947880276274997226431633874766660)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69726994904505182023926508780784848053023851969456108587048109719293123562091980349372909270157339774,12775265998220678804257770508992953493184820728499219541120,343615579333458902830439810956124040321,24345959509685808735095270325447796445886314923969207101552944935381253314058975980675,312389269266093624316066273627577461892,75132985254507524869315511278617451687354267601860733264997509,24345959509685808735095270325447796448444121222482464807069602755450898379890362690695,41945241321511058780127383565479048,4679299414620748650766895116004477864341125319687037698038027271743590221223501096376528285144294493895371915,14185327923601956666522034866442933986346664408945567284116713178328607949443259631745167509695630,180786690887019920381739585985157639311,5516518345920857878089835916435,80356661767205336419247791762621884832238187176470805066394773,204715715884220399208252957143729351831,289791501119667565757524826864502844568,14986323062072297947420168006256516029322678604829312072846853781261940346610999838003778292296859,29858074029062777567179831458049180,568904797281274504812975873158185353893626759344567424758083098554016496853170291619148345862222258591071439033576677,1406950368939949107073995426726954530306998999320308974,30505962323187766345569868097269054,348932166708926524136348511668171517248,29856905399157844463059628914552191,8511596051213470725138587300491955982383106497216831700900368093946398084213560369710186063048162,3169263123504034410500541165027,1604408734238964923575778960157139717014373053010914793,1039013189845394375627268957579584470186973272672974479888250781268937513445456068926138068458,281811183622982011441178769421579333099,68544546035087536803249569093855248946055077331347070259344156815139506097185344959692220791468218898819345133037,413746886905315575025983226949655741182898103890240014653360440712899132759189565690775781351213851973905552629637489313765652077462722416662028188860387724571896294911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 822601033636289767495518456440890837728785250156828772632071406714211948252758794864256705213333367954407224983110293361022600347916948404750508475740324331333238943323225917203598447885509786789963694417303534401144037217590917350842607063788601020906603256437744770038520940922170183492389129485887955512530423194473057636609202655151045611551032132196974325887706747583898148625564623758896995274448609603515092356064040316474535308725429143519321547821546549778271033950345429564582260763494623482469789003011179325061338002852973914008383424044705411694550276497602454160803470152883373103861708746714134745398837625739078531391090806395409639413698708265069380969755180965212986357354815796405728203545596089283335087015824792207915800576640984860235911717281873053810111210329066292816730785967935441390439939003751905704955359747716115192621195036425412468626377303974943283835655244804705450806877994428145308105995317623663388233578882259201192532196513923428335249193056600741875949495042473997744475848786104874230793672504910837379680434514849356265045324713827214392934123528679533408460760206285672751240070443526413421518379421448571100393454365412261678538469875490713373908811839794942096207209509760376379407528996101016471826911513262121791720267053024466240385570261121144427322054544671735012510244590790729604412283534462138083560720041806088111642920391512475054962492490864708554303288376284523469137151332140074997212325569329795513236649344921544507592627100098494590877974127563222002947751148122013083541862565534755381716906353152597141663921866575851548853513782538482296724998115107651550567566120621082354800143289397807174697174459388515251401758005952798402679330145455412564427843615835235195484877822851517920855542696870849970586709202117630817920748260579683356520483036475836793753592041407383987679807463023114572876774516561762973912832269818530653834869659831345246550612160662888289598626531224459295293547804204726271444106680606585400471898166255361153726453963550641947984363368558169076215767027037197380455303407452956439939637039871118946739484447948210106276512768386249280294746135549469969884941413116553102548814465243375827233422763062415098153989901487210115690166639513353788663205027311289527114347056987885939237505415232545731852689755946617163358200414458537363581790488709745867933053560993105730882992090710789477150992538853852266613274692826918334323458579182750596671315793980717011496322660843440775184591031142883186109107472843909431380660424738361933312726654338073993590812272326048449965770922300037374381017770646850373072266546015911749367040840233394742753365941127540778808589496848139966118694608591375394306586188594800204743814888963570000533685692961010178105207667463005544501895511763576281978052175751029877210669075128878698496670974201936308848112849893762478778841117508570)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [42090562382721712192308020120067896026654687727616027453084891701064916243662065016782178775134088661994399969098,122767958524497757726131826084276991086429218282634297199881794622695223171528663928160827146294636369,1191666970797116337774285499204480443706322991785892702359846099746717748689447761202039434131471834656603,122767958524497757726131826084276991086426405993931285001960051595070278117308613298273140164861734877,1005715116232685631293079077421774812017354810632171252369608771683611640883317588005958513780839430598631,80121723401813177230457510047640626074972431310286462948997651397742640819074140025518372784648294070171727933427,8238818232178160691547929962761397133148377175382285037202550837902841535452429159160892282184432256777564159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18868147042293312965323406059903013564407430475926988560669282192079651057808283045742560879175018660152850952848192375243150302716833123662685943006627140632672873345568280000695381194644277966458467552554559019065594520703683061566508956030866237425475867354637050762560937296479284446726475771656592689209912002754401511465731929211744636405120637127222960526717789209021799784461012947867741795731435094680746927197225034540348614704383372429023063143335585185580945328992031709494541043855857857554613796570837008116288111476018511669937643774884211039574728571815446506741755547282149835161528258123747784998102728045263343166136165253063104597048119074484069182279919566268550873766535033809932523103047109190671328208537561527573201490177650477429701269779077866524688619888942890776281547861124261273497566515677444730585732982754513363317141549021450988419645098179215169833607286168367498885935205714402934019586860873457666087629036156041464908905376461491999946309984430444450388548318211625772164141150473947188713953053171533082018403619133390455529713640232437115813527640743120176151438659977750269928440868068004599573685853695994621807016473761447066058290539209105140643031491110779380161893578034698698683522931426569718108842109699848975719464170962827022685269612256175977137708504391547961171212431464419530181731519683509247254056344397395671023310147300228349226383547705519176507781637746619921496954512891592757661619610204113400639132573021285961769316186702182434809859337468874126076079788184158720641129126664737264480734514545128773775476380643613616921105269555112374481214771819276929864754053439319189036036635181694496672019988109505454053374208205660727734497629273064432213531860329263007449086017247227193310262746022044485061803293620492879719175774477010882037537057750573202735381816376522324393062744031305716735876467427032401468172086293429678525253639256752501563962155810186246577951877379484673221103085999485844889365775576253749722421375902858804691033438523756243934030265999137196529556512521677986307605925929546029958188133263554152848188531117562298506765825373839846963719254348656094449123710217585232922967635629179741714426016224186220153548347510614479017088281008992863027090146110969786385897440268292786318912585198904215347396327789598119616062961719489609220642757915002168908301111548037276523961667669204923828963259602547139273942378428452993206858495200280994730898363134763029654488283471427261206063012843693825935034351430837890314255977843349717198075680631803506486312976597412744198432535672433947811669689245616365255607442620621781806247651228276864770803050470802642739043570435086311448454991906819977773214547142128119079998565014686074037467243310578917803715833336859908737538447460109881594356581680)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2836713455209229205919833761944804426297365,3763488853013401896058120712214,200602340649638467309850074452056441200032125431834,2971918885459693449108309365899389214407314950953247600568263050488091944877830171,69726994851540752180335307165630103407682408425200285294400247194161116453406483639642136284374347804,2971918885459693449108309365899389214897958567910274984759125922454950439466315805,69726994851540753273160669599763489350627780705495010819177225784119517136209077700850468578387931166,40888108580341509579628606054511755468639773906698231529391062433676759426277341365306773484794325897165121105951,7339766774710519918403202588696904994321812878256498239691086273057184757905656782591181331246239201573842976,60127369418424751382597022756174730251284745110053548584582496028405885594566282543007372269673964701129730273313,895967623865973224976250072896977474724528853340671212041318245521690487914332940246958439195565122236450,4991224191936219431107007575013642024980441150719998965990125041330958742911134472857293177724149295418028067,334955385490157646476317540798560300799097027843671912688771583456680013220063982458840809491090432113816645423706148,492563410275735563326268111879243243742189918868099286346692467756946615850490210864032572477804885461607403105660965,492563410275735563326268111879243243742185395408194829303525919519503097514357372634235154506980836639525413205422118,492563410275735563326268111879243243742189918868099289638505051421488195298199557024904163744537718225658526220529703,334955385490157646476317540798560300799097027843671912688771583456680013220063982458840809491090432113821044543959080,492563410275735563326268209660451491898847246832674383023666012575171897800397165299778254810895165129776176442748969,60127369418424751382601099812066817682176030613848703676209835842485775666361333072738885665183185765850943696938,40888108580341509579628606054511755468639773906698231529391062433676714824786944547498932930155923925423878156331,492563410275735563326268209665425209930168170128248161232065892088021496615841735646321278562559234314945773839691820,40888108580341509579628606054511755468639773906698231529391104338583214021928013601646945711916231043458890051629,60127369418424751382572569372215502221915034590940794067521372590547955791966144862917253336926434343577331019822,334955385490157646476317540798560300799097027843671912688771583456679647844654649733111258569882253169175714341171249,1861977715034533388154438878060914944461177062420563242758905374465478610260496320411248898098,492563410275735563326234810418583511664976789397167222859337412699389351109631735140970640375104245461141593459372083,334955385490157646476317540798560300799097027843671912688771583456680013220063982458840809491090432113816645155270708,63885037550862884547224268766929756925977122692102014866739734799815956778308921954344828116772693022154726420533,334955385490157646476317540798560300799097027843671912688771583456680013220063982458840809485045507867842719317602358,334955385490157646476317540798560300799097027843671912688771583456679647844654649733111258563837328797087804260724791,492563410275766923854387998312980509677751218248783102062741126820368535419037225963182941755038424842324496166793272,1677031144686099795063595677013812167094329,2069129481395296976457563914099343244439610,69726994912656807556429150295769217373389398239230631003371207676046927884917811442071942896727371835,296348689945574140288227841186072373810432578909483068,204452714711857725291517844451858183456302738431367523438330385660326264375465771319365336134659332536484580903716888512980693054,204452714711857725291517844451858183456302738431367523438330385660326264375465771319365336124689960259300863220520503728553439295,30411318518869370923228038162801689638090761619209031778713378887477142611028471539510116251523161901810359171174971044114497,1287211732447286754534100805216910468709013154256138306,270801414923405199108973998112032230109779730910939500574986875568076000824014781158030390332496859316325820976633679634659127363,1039013190148936390037870462678329149289346940164352392859724061845392456777429552347892428868,285804709201802601688288724543343112262,171946057998943784555796704611007161692619094852215896105678835281182181532186958835038422176646115235314211397519074604190021296453071253575,1508504949279214819344502988462843196411524573738431692723497339307242594780601392373643545566939749999615239331301221652411172630600,233962301564951795799655930492403626057,37159741609703309695206128017846350,1829385139413144554587182791296794877744114488272835090776318607129431671762740794316992655443,2572472060214912610792084768607829807486392430543226286430432442316031546002693673211659066662147934935708448501121790082,5890275649404494349888238497711018918839556432196592756194352346534166436246757903029972685542163360166031562,2528945550636690743959642716626382103774960539176954270474483110896212956762772857370722301585036127754365789343832835934661155860685,69726994851540752180335307165630103407682408425200285293775815425608893105877487434271709148274078023,2824649826625587333360741035361582845850936577397976161865898360455976028371889017509834242598376102164426484564482961736,10714348990230660026388158013964247637400280152306485550239637818497850007491572098515490912186697,3179247645981311094084354617675,199442100303353386691158201518375848165139272248186539183886398894470037249947221512958286,87771946927969566936305191983895309653993414827959874440971048386046397584757057345668675720454451542,2341300877963919657615828588600906279727447,87771946927976529643910583598404914843830520255581934762103319732091729058996792580125780419071291751,191832215134979855995984583745021847604849799901548,13384332785131615422671942528387535282252885534899137000935712297015950401838207205647663393681777,29089035098831153174748398756677671763797077948226049950322074407504936085654018812783124009378468578308055383429383618408891,719027789233926692341119307369636243380434494858900758712520909297201745050197477869682991595843380949473,719027789233951138267294149060752767269645071883223951849855741500222000563916600959172261743301956317678,3010755360490732798588216875463501213916979449685585067362457200117808264032848578576107180068601079457919290601621302795858305882785120116255045951665593869146797743488641516560657270012829889557079479424324890034845102591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 164609077692960303241385571953561537840808967698288790009720748568530615999055904372294908744442312844683057278539654754929077385196845478747099398685503912373374449888455068258435540807870751495169599255099910691599371017389060095610525533039577714135683597017454468517935541218081401221220402419884762329276970874715020833836694767935552346247328941461931943504879394810006388182969576467485286000115581118847787959657457871239886056964215086060084743178169207768728072478826657455305646171170826167172180797310482706526309280242388256267170088016879064751143720101994888147610647051441729100514591107868356981248410371250532566549014708915184214869840422716550359342459268594144566970632835941793009257905051298073811942246600541040237107497273789025804672382563391128849551977234096997190497965357662895494042500109797404516913350649306282580997364531158518417941171399383645464594438984456585906369636154363549531124849027422707522852483000323149306760569511364580433266451252621605804077522909211457245619194933908046286802204417645993028780253304621618292310723815526152232249055532351170225333557280556711885155237831878858082840093423899573757864977611981708393160551983426006466097862709777724617579056849110365081458487811909909930349758544894866489347346489188934527233780642828401486404334260728949057857444293411899520814164540562712350025598430389022629161836307097258231310659596852527150667971085003802202381441997208485777429050861864214489363803824148148199216198946990840372716621196537535319986538166581792523728835837739926280781135321505456379548466645366355192226011593635145228702732609883608235566790071841933654338492782216146368192509504039815871455806263272350047018096409689908740800098220985366796108091700351028053032270868166286001176398102213048421243848073762607186025990944363438398201877895698663818378667589408096305854703124266552970103726235531961420314831514786628922924944982971024081290860942236354173671762673831856992599670201965538660439868366286671162374366503313595444943738559766809102736519389184674491282794836022156228846514732949762641593058049154559282170656236238913009239801492340058911716107850227911559513166478761677340875165637817439625163367392618033297091125103909837618150160567530876343906992020152098378793664757831507220894768865615605023008418139657071994837224560903795389369557375119505142306730815443217759139490954259226079350684512816328486214399679326777735937222047225077872421442652476835135420434095298163952757771275694243106937967187493429985804263106969347497356708949660666451563859807863618250612432920490888883599360366884822469034217562240636730747160981264172626459255158350286244913654175653626862228860696763628124860328114455698285415561419820283755973255498812027531261216618620306060666680178371433203437085016492237082039253900859820330300444529936876921340849100481084084819790419624618402894148468958189366813612930473444043900620743991275342678073621667496486766936369122196762502871267983773388766017842546244747559734669945698925631513444104657461727068784702411842083832061908854986651455126999104535876)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1307903929471516116502460695063994068514938579494355410613466652094710059023326597534042927725,492563410275735563326234810418583511664976789397167231086257597538822440531149412143095229312837747506372362889179759,42269215117471162128214846781698672,38483200975581104354310526103685543785501019648332001782746805751194965902539631397713754056680986407487385219697,38332820804573172279517190376323294050382789092183454774206093907044964995689757353535850662282046592902055965298,571203541823821846835146373374852762227373957375234253519559497821336250209529378302565015782212428214899,4679299414620748569276005889045928977836767018089021078550473611253235061886660004509667144935977012162572916,573444380992369418655492769155968627007164188581089112466612250810407762027146813808261239456055125193333,7780118508980313275455554429772710073869475262437244776396604516449326785784505371749379908593934802276692598,573444380992369418655492717279302734727526281373670938197106005390803853003312161961037783558523919118967,571203541823821846835571347020937691323943267768171220994341600936455301707796993850557465982790768112248,573444380992369418655492717279302513817708481200312569841204987629307097066005919040796171176771399561849,69726994908579253976602891647143355607898365855198557494279023906823223200453994419158689510401880698,69726994851540752787493453780778618567233908242288906807777782576378043884717023291532899239977923195,7780118508980146389234718816228181352418432844014645594474674549487718171840920893238472829039655753626006140,38332820824731696212876102946168225393742964564674293149096054366641115125427278214655348327704580624033664578173,13070025969000541653738438386766624501671654856453500777086,281815159004974888111431009471082803840,172635677491535738355497951237193064503701744272401160180684303921130166764402475507590392393450931942087064414838103934912017039,46030783411750702559212220197982243127796937699700904702559590072280531731351289928812903818031228244699849996706664763470481,233962301564937288689874595938543907474,13364630300459275581077350427249839229243026060363548603028,334955385490157646476317540798560300799097027843671912688771583456678551539884575026661524184931305406368620788953750,28559851261625537006045940597928600,1053713460474248880069434960260801218163010672790090393,233962301564951795799764034488533234330,81921844586565923737435838173670422646087123822000190407870977844643373973983031489018748293093986023407085531803,38332820804573171945699947339583455907483579368626439166321295556690227317726670701790767590807438165549051392670,281811183622982011441178789212788634272,200727545039833596032168967220389950113,6477411295097785770630819515169394362616615263701045134172077493908653126340463222462737858616035752189997735,4679299414620748528527825602976496082456491622146782124795080024010037514370363564779770748423866575612916465,8511596051213470725138587300491955979771685049737006939244543754015157212162917733099387643605832,8511596051213470725138587300491955979771685049737006939244545083243152997078790636906447923950474,8511596051213470725138587300491955979771685049737007162262896738114820722593784581284361809277879,895967623865973224976250072896977474657124045940763157197709205698805312739541997686674501008857640317881,1110983119115099470177266511064391162604465609586905288105793109204799493802171294276159636593540476285887,571203541823821841861488991164927905121083138025334221856598550387485381908399930437539145647070023627742,69726994851540752787493446543331140735982574680866731887449717389771144022621280924531799448826786815]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 82184772398251990901810216449855189350787152547663347406554853469200694084313081908501161077205099181204626752029259604583268503402227195165768547377386946521389927368929718508511853088995222006029879666693851377717160564604112884580807301340580788400244335342963380988533626164522207231087625664345494856900244379269779553755142203983675360134811147825704509517928870218297736346429281043898458938459727517190022072055685574504375769619351255043323300322554342618378624123697179799600459618894612983017673882857393654662040734998306412281720732545300304004002070821894552504582343309491307468083307895492660255155545787059561037131797570202032802443017209941820879494430631721840254991127413806069400837222574506545422551492704711198310262473675508359947672344733276355795873897015167132205317247551631941622149164950006006108425599960448005396228620322399763622515563533958608821284084362543493178958914160492432839385320775007192174444952644150362086543938101432471593812907491116807143142827724931345092423108416956953300526531310770430227148480461825686277193907215397517656718768470217976171814829604620298967147849664373226405765265721486653501653709661579711030022615152685751662985151990723344103619507267057006094849188486152406043717182876754791476612236575238728614801493349375241512662602006658623176394181354708275422665348342489403601057507028491624500282617754242361568863106189603644177523426438660303324807777808695628316406137615907833407808559994810223968132973274321414646043378609513865159482090870104045294682027622663473882885014234897633764272385940629279640212943128205531991923056233657158626091031369874597557859355485699076330960110288496988381364359404835438913904378662478492478844415458520300751057270612386364547071793243439648599119867699435151632222252122197865608611574022311468393157061628976183791377874672350198469664140598592011323041477946624621011548240999830709932209559529055009806695889101393166258289755096812679367595701443533464838032256130251546816938889782717668486513462431023645881360834748817791994675880246657662437743317469835166463359285465513187080546820501720560707038482193871719199254256419454972215372050430327234586694430389379303625378592069652180581152425968856856333000094504888359474256663177567431840723198822869868187783539219831663490105567573849166843049459302139610180402402758393612783072464124609754630768024016248959514116479990236563186745224550642859710657563164854526598068392652752975954723951259539271528367232012444892159147436661990511294600770400555835875158804309202805501081057647357915371130597115725585858667274065096732282757865584704321045434314987513226707737684768978953515954567734846139967483140608418979836774038489720076284281356859242243386831892703582111948984787540398690564851431285121907109130686540461510639500544619139269019653481105447330191835768121291504167225832705033759669960104433484156333209291633703755827949978076180326695294737512702644089592)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [571203541823821859767371964816420316927962098336531567577236089028589231647927516709939182604306494895187,7798466497908066961330588715650915580403405498707739003008776146854623178168588760236022120515039478266573914,233962301564946962457776901598420677723,16719242807822660598935710059638356183308594530237354441866236337820865178850183365886506044236666288075056152551475123576535241952703594,571203541823821841861306836300841806940484763053634034452818215703998723757118481617478128657486200288365,79516936981805518511954782910502770894913564827019012913044106496724518190553980671373013685365873061443372430446,9780049302123488747350401604404399557363493598576604345651531629361543129071153650803677414269349384174023791,38332820804573171945699947339583455907483248057838551726540887289193231352122808679964432847223496200789384344689,8511596049721319150110143383355663206472511379862039737915019398977850071901681608848335221044338,79967857157698094491709563185086323604169695876409410328219927316807899743983109084978905903588127943145432396915,4679299414620748528527825602976496082456491622146782124795080024010037514370606933881927392217292151531353204,38332820804573171945699947339583455907483248057838555141259705416909944049730018151472242292431066248778782717046,38332820804573171945699947339583455907483579368626439166664580551827954969441071264818069463302487470826563155063,9761701313195568175257515037241982861837121081954668994920816303952925700753398610150224212272697442497049720,4679299414620748528527825602976496082456451178935370353522481960774809259418715329808044227580105780969452665,571203541823821841861306836300841806940484763053634034452818215703998723432599927959051401874330179712122,69726994851540752180335307165630103386289643927445560846291286096679531639304357435026951422896878715,571203541823821841861306836300841806940484763053634076357724848727393708425096521278029362066668600276092,571203541823821841861306836300841806940484763053634034452818215703998722783533104035445409487557274743933,9633265390700124170607309067105065993152513439269834353786206029537816251578668401573670814359864771833083006,79967857157698094491709563185086323604169695876409410328219927318634776790646737732733511944483481717715348075647,2572472058110471574152593150819267959145289876191751461328538469342621520614851346082060874786416843428438678424181126272,8511596051213470725138587300491955979771685049737006939244541759848575629891375533818484524954753,38332820804573171945699947339583455907483248057838551123865492054401779309232182857624215298359925694677209166978,38332820804573171945699947339583455907483248057838551123865492054401422470082428518605993400696352408741102072963,2572472058110471574152593150819267959145289876191751501773397595529797232530145679001752648781454384143291492328670344324,851172729022417140764008401923174455789611578593094268822842149701340910440733483318658393871235567170693,4679299414620748528527825602976496082456491622146782124825012309230046152649674874042242070125090690255926406,184143670566310402752014524958843163624453683317679649990661296302153637058178874328094584684132809324464062918331376194977641607,9486481479276759593864216529805732428941533279963064361822100821131976479323267058347812022652823132182787208,78915710080615417205615075877724700615905390094498483026143060961561470100731764502307168752311751564187125527689,571203541823821841861306836300841806940484763053634076357724848727393708425066810717086422863680427373706,200602162134785855818984475857304608685577465377931,35374671670205659435571497480664356,3733778290889762963962656634149,81921844586565923737435838174156119516442523220429188062622896518323567920305327921485320142398866440375719015723,13384332785131797629381936030153654872721142767344765309029380019519392235994723694028271525147979,561516921119437101492220470016862199366083193498395199564547455247225766178914576606117246558903969142861543529100668,109644454175799686179896812721571262894308393891975231217267110052300499320350409509062631574311384457,464243218322077031391608169647650345165338943547358395339982296868076324067421523416905546516928903541507943750022551,109644454175799686179896812721571262894310201819892625513557866990350701702113443307246264498253837755,109644454175802172978507917789801730057128893299570757953234621897430613449019201848872187382879860162,109644454175799686179896812721571262894308393965552976841789438815529713025375711953078606946438854103,5376818736208603272447851281005598080719471088703799223283652334507289820573604136950238690558289826401001749417138697727]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 139359513505533965855342124769630335332051867523016211197981462785518642317724756550170854801946206048616395206837732280138103712941029198977926324460554655209627436980339779239898023621518834931351033667131366352536317082430895696515375782928737915851384282277648929923187827414564365400285700142031390251871244723855083105535009424554178072092670683330390134357688820765314285374965714799126950009030904987318984352919122356897973166973002635237184102495022313231498303460624079630392175315179542384554700251295446274768655324598881274137839920007658743301033540749781779758348028399442606371654315182986871710855898163293860140801187754460929960993773029536423633627582972129993031472492581763478272461060845166380666734782756944062394412548418346220929062429620279434870979084560660122625192792027301025346368099177559312678046232186819014852263696377399077238655717166260288274415185689250179793888356483833029996986707408861633584502398377546218950836649106704729726517779811338706410619463210754791598294628706055567966170612542221337191798559034558351002655423478510548924669831029110999024356436141820558200900154878898150092065727184035718162140617785466753598559980381007754460126347850302517137119329866735225569641214078666724008617917719046684380752912171479090289812850113435090402326961978610045658208794560931917674080786669648277158437523360433582459251382264153933939207106033680184618956935199045976522499105212639096315968427883147529805354064708683313353612625518733104403339102517804329562875465949002339297952190389452259892314549281217605320809583991908802667974864200176624709527236836111559982315299297858076826913176753252853202194400282240282032690661493783997870937321620229359629610501010018959857684385066281845345252150082647346947435270223243524041565097280942135064434032512927068855314957986660712443210417776307576992061902919900869851121731624288400292010635562001833363915702942525624391975206380210585290780007669143873617989751531212166399513208903313646878341928016567056267345804135265726756866789415898828853795030987308143929454635616090656324516308865014280436350097240020257505723297287406061248025495318092742928885168703257053497383701598603586719650181619586369047296758174365138054686610018747817029770032319377138607436524446866712733018280641504489400784316604507414553834740817485010102567360402857380717934147777957920316503568812047095273170081175957313565195631656294892578836683783659983098101121139738873672115078598939543857167175177180306640651492996906184495176308386262278696743553793823606096667105961636504618347418934708616822548750134935238589482038110631906110725444219645692364780438645977154528896615518941880987279865497973762434059641003545541291275256257950399854862284790161411015934625432011575845781443861617876106978496353820584398262413382323837832659825863407922008106549090861053351191550584999195892258560226601735037158259727729671278854927283220323718712050316852980166163490918604998122512788289769180307006934899425790659863755496334)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1633829685685033890305412005209494574283173522480905210715249123991411066985460470523386508819,42090562382721712192308020120067896026654687727616027453084891701065317678864344523991701997271623222696268117537,1112348475743405452220689908976693765053997613702425530552397168956689454246046273740436781027,1677026496120563267219174400007322886518757,501703832278025551160893236504549623313630524623612862132338566089707615420699109142711353382198536221936039744138155788456098767164719433282524511446660699831953530338800127126109675543295120433390089779199]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 363048481430360935471686641126574585728069079276547968630744495931479254176020317822155123642503583085673897088757718998763733233554819305777288316505218937688269712662966743396598099565288160918120720937839353485191919313356180742476087369847622824671120059807736900033838847166658986189244767630606252871781910482065051089506231364871844469550654428342143636821497073664367427177910964331088459868207852771368941741506182237321092253777150482778508000831411349627661798636347387899824779524313726617449768345087322765114755131502873826061254883631996203547540274493941901005958200572917994406348640073464443947542799270194018804919142736958373941309027641017703507334825251565874434197924294514948351938769181612132183514877051723315441120174498998055725333932291926625908547982868198619257880972785524119495292602775857498858310797989457488056783707712140466871172777224432513195492390200987089883275962486677936744274129811426510154866352046401019220079859282000399163507757657564936463028082519791943720688627245236068637962230592303343046536666807322855156969389850587263719532208861804836221688430291286885615240991873164418652252041164697793604358011531616123440029294334419326250472301357806315058239582425462323349840962557270095532255224436162580312661486075368197391796282245371148934755436351794068949076540880007107487185597716465456087378059372298140567950321547423649146180681638375122919436659448811497134496476210100731480119826195686941475910831120479609349953773675151832893156764479497905780540319014810346567609794439101225639487464490463560270746834612987655534421759049736971888077981101886009567614158383185875555439346681696254699687723406996258284022563359482720583498463490533213500417953286600479943762559225434419485106917884536808742911672839351183432977577500406508113586555355809033187626292524446822665804774646924248419366891952191849523141711815867341911172641081294832579864627978678266775016159083288649263169966746521745386688990564825481627788425191744180621198547415742415860140113503456940459330606681565616199024189971674239508157411302462252002315172400854644593252291418547925310006148344809762636821152047801259272489733390808616631657861934052103602071919628662598292967600207317684104804685522702710775657342943314589589043739884321282833323085188437232094594598741136846099431905209401629384807546738186888029433225600373024347624375907193291151331778563510015348743855401143682613214120592725721062480237745448587589229877491783555859975132807901525061535428628763174328479360689861737765802639179064032520302040298757011751091875570665503683014190857346659780124641832794513885664504574006752880554373844291084108479960069553115996884346511281878101445766601197669547640494495232072505253533968350424153752473716218276095383076)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38332820804573171945699947339583455919244044715616011211089520591378162337692261819546324568649166960307506100438,38332820804573172780110627448071178693177987281202997338800203875093706775078221354244291743439951524553226827991,38332820804573172780110627448071178688654527376745954172251966431575370642239991556826320919391129442563326589144,38332820804573172780110627448071178693177987281206289151383868416673154484424382225835558476272715575676341696729,4679299414620748528527825602976496083892095302199220118541201244064717082237581490701320912272314785197045978,38332820804573171945699947339583455919244044715616011211089520591378162337692261819546324568649166964706626353371,38332820804573171945699947339583455919244044715616011211089520591012786928359536089995397315545850231466343119068,571203542291081248575723730226783772804912917998643730801987019031554422505396767121961293837004599048413,4679299414620748626319478367702350467271858000559894475847157181334551632306390336677911023885903512194889950,38332820835933700899997061185337114254477367965018713387459267297013275322093320504613568976979332241646287960287,38332820804573172780208408656319335350505951856299674312345022100375656682032657099926624833719619693326563916000,24957435293889995082008955744927822847603551590600991563632452289101268936096413164067644137409060254872234447558841699776737,24957435293889995082008955744927822847603551590600991563632452289101268936096413164067634168036783071154551251174057272522978,4679299414620748630396534259789781358557361795714986103186971261224623427356920068191306533106968233408313571,4679299414620748528527825602976496083892095302199220118541201244020115591840763682860766273870343043954096356,38332820804573172780208413630037366671429247430077882712224534949974472126603003642950376497788804862923960858853,38332820804573171945699947339583455916530167624116412880849575630237039497381246553945373848974379846117158402278,4679299414620748528527825602976496083892095302199220118583106150519312732909817830873548034177461078965991655,69726994851540753273160669599763475870654446811398081322605136173739442268562094607441886922275928296,38332820804573172746809166788339101480048516349139509983745146317828965916602498292312189042799951058743580539113,21073691100040983135458043091511443127783781004330545746636651963940836711547798096284278779790466434177815425670253209827562,38332820804573171945699947339583455919244044715616011211089520591378162337692261819546324568649166960307237665003,571203541823821841861306836300841807115734289819240737131726825014564542591530496932806156515801475168492,32890106919372978269487941809212196065172768769913155994729023679388733621653908032889736389478642752460531184112073235871981,38332820804573171945699947339583455919244044715616011211089520591378162337692261819546318523724920986381399996654,308697191981900039787279319313597463437846472349457661244392276194539569734944196080642868144287562839305217495141366095323183343,69726994851540753273160669599763408465847046903343237713565313288564267477619534323503700214794008817,291111202716540205128312136386322283673374295804334311274837688388708718825818790235503068780760456389483461872122980546329557240,38332820804573172780110627448071178688654527417189165182092568535660203211134552268292003024933255323945439181049,8511596051213470895593589356693551733033809795473396835503098375462722223505235814525872833149180,30173966186362995947853656045918353165813535441125625665308382164597966169674601478397,2572472058110471630155507988177431088560254157527235885019113338599323001293598257231011475068541916803019900184428656910,362233777308136082735086428895001852176,1113269069662378245979127463250788870419693921083788313884349104152569034371168624688219117670820486592785,5013510074847693442567828690756547043679810949752383646746688995896793911787567234576481259103245318081788744189496899876,2025000769495872271231927002747607323619807073602043862700786873868241110708463049024681589065,1113222863857220233401111183349583272069984690572244782411835627505594789310854254686959756695684700551571,1125549915421391226243359989013893581877962308711463358,80122604105281717885177375318374141364733244180567794865739602459901695774528619645055911898812671617969932057056,28559851261624356414425208422185443,80122604105281717417917983026938217006864929417260835765581598178548097162936841805681497878585007129809368758764,80122604105281717417917977555289791136777732402976549350153706072437279731703231015456396196154619883961771473403,5376638963953664962987918317151030456589352149214873690879466567641475111588522286117308422122898072166317325415115504127]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2079128368757159410101840166671503875340826085206589291379555007014383342474950756708073725688510864679594416650490378424479683272998390279383148539919136552606247253888913497200218581387776372360392221419303619274383610546452396992344843272686090641077292214062234757920778548536502461269337619670802393423630889027797468939670488747372937863507492206924099924728297061313166471226052903790924736159649378729861207611186559951930811811290282190962003534740401916326283763138578350795644831598862148875796840700954092456942217553198330902600884395302848678192370440560914146091766004745804400966404294528128191966479381609527533373917341750811427559881584885512922736083464197939322708340717934877863688180598289295999590521382329933286608135642044098614233996738834379775732714356912199666834690963191987645727968414661181084940383254479544261791288995456879123223235721059523770615205275081769234169615068258407042348743265818422812872899140352744923576396493479860696826872830336525784720162298773598998191967179749875257633275965354669689248454294292973458577135141440229121253339195853635661190034985591088884251572213664191746454497751245311110669716283516111944985188709945496609429533209699516861525724735605008758541260861319323368685349170188647128308531043719234320705183035957301219179211089515043440966055798170700765115423179609083264429084871173095121286190057463130056387650023001270200172252226747691204061435695253925218656270578955882018317326381334682862526251549072544891215609908475304591080383082413187311027391171605412195187714206701000251204167360304935170504319159356031247458138440598968147576063032101910372786226035153278443729467924690393519258193087413475495512712315429496718765113105333273582575030297654796729497849986596143090389550136362123064495976364942126218970170597791041958422641452788434775447564790173760924157030549115245158574197118360543713655416691993180667263506929462703170150874844730152451965550852492947183843600346978756757633949487146497029939553676886596469608084884671142584183723180545724601921242788970014668588150039860025372191509567325307712026379425000673410502847887534616807413263708007205529681645256506417437313909985672920159727805547310491033000137696966556218517779471490070418133740315200660306145680541365608028727585041751205398223925245796406497353089469476664520231786511804111677882285519806318687293137224019207433860609001920634605050776653766888398758641560727769537617821426276495401680499221655200536359017541267325333990426258870041171692354754646919408615905423956256534345092501777544947768478897707104574808504436201191867529687623583493652098463463895664292490058803223307825511441595953297935380444944493171892908905978117226916005874566968087376007263514260766619859586094860253287580938242598847328435554025575701969737298443136050101415647932901665622724980517528418984903076157864013757821470531139428967917878248726885192)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [571203541823821841861306836300841806940484763053634034452818215703998722702403465620838727791768269601508,38332820804573171945699947339583455919244044715616011211089520591012786928358871475997504857609398334533272713991,2249014550538026450850699350518509300052829385872454443010821214259014142921784424903105329935,24957435293889995082008955744927822850587673193565668064828813992282207846216941876847685798813688648973885573728775232928530,14185327923602988850189588934440184642751675153466027396928508009694960699288839323009290313251604,571203542291126067348460527883830659437988189859997681338399052395965881754770937569544323461284225989397,4679299418448837994123716116169542307497597289171134875408078356224758224341545483292370124978631348079147798,38483200975584932510501267461050209200091038218259084838334821619391103180803640625814608673357486339471230221079,8511596058176178463948019677239915042069707130645974672030889658175811696346062850421293987248920,573444380992426459643480363706252414789915486117586667908106245303961946667368656643910478672469271100185,69726994908579253976706650405577818467422950965447457851051219664279624636111866366818731067934096154,4679299418448837994123716116058381901719345800015857709200781870889186631823312798259764659448434356044020507,3644641772358009209633389460253,291111203856366368484213961002012862023696004584931534611272626052954727622647346589468199955177478056747842656447187463308426020,11585384212481979188521294394324400130182903126137258917396438215419017557795084094385505758826919127853076902646112240154002512402299688,29858014607940891868926636300090154,8511596051213470851129427089564132690382551552137240219847424263694446732980572322624452046207841,4679299414620748626315499781811072173582475234831675673387105436930453559632320552414450098871024156391095141,571203541823821853797671638644989166281307801329639591016770536663861934646187925848403890202793264397159,4679299416261286863557772582936095927334347090509418797969714687469049176532646574753875497040449920271760378,21156363473348169987325411505734997213017341012337258971162609354529552877091125813584957668380698139593978906886660864195583]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5423904303843199958056943019682008725126182035651116096020696470893895049231140773666354799781771103513043565494945829321657245904998502968777248454961004922182146281620976729309401459560432476960344389693366600958105480545844301152368407658783327501449058193234804786905301241893567852822716803405583198099963624835667199802596740761533357834473200406872907572112123552388746799424377056935317109633038609771434177197197905545614272373031112431853551268287571574506598605599179150773165300251657564471839526430006048378123282317061961326297497982278970341172646662756504848824623457886476003559011720591476977744354051607952772906935366058347175575317482117605296607209584824516926587922550499251746206794900887797678480373306222039875783315758588416233499909576642580067717518273941367635198151013286211168427802219695253548178646880157781793531281394319907662767011747006370315420752394444412667362785994865403085057370572801312350498393523208502906805341432053636268111495221785783369687184680486711989782785069269685178254721170207167120591638217419553303337805007129564953130766578815051655864694945094527719751142613960110822756334149706988363247136459623070826336084117137530646565734345970734164981830737133835655926035329959239828529723366992652563088593094805634787842953533145733119838072380682901755260156628085442036669127552064494007860828714281509037714691566772204141016199855754417841461856435975210125111984570634764610349885979168887996887850870456532613554452157736774452260895378822538322086431924897336895989263361748781727246992314416459263599253761546824864578764689153535184439380104472486277858714869981274261399622090040865036114607358768559141853531113311290405886653821150020768990012555107785865052091327209892288316554488226891198845142854035594011687456598130651228099606493776697090520333016960871983879654969105700316491896628029944463302819620184863362011197207245529084420681031984645074997191832708831900789693853216228014142628298185874615611212228126213993190096539139709431129265169958454685794141729458380788743654410178745201254894359397710100157908263888143754117256505967010384289007155381927341650748289278847339915713363609060630834659277715852677493727516924943189491582550987591330528669563869303973093981778339374633865135990775680783355914024621616820676711345423941228756052864680137136920609657432350425040797990010748723797746706099423992366915411219370222323891087346406875738772711049953542611158438410016738208427463328095000796717900485644750936575124380312446089731244865180034332544255473628610753331546071590844286610755356251606050170812829583353267154884572229179954731247780853194148063339416968954139999889628021962974460017378552388763376936264765188407274645962191410649802899356097951813156720516061391236145663861556051702858916918901382692428515097312122007980869876138409312900384116)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [23139531379716811434891188374297805661953309193626034426424036373475500517193342739330694074230725185513009047980747685739528,1039013189845394391007010142769059166306463812516752956524343782189263514257973367475823295833,233962301564917944548577176365174406491,4679299414620748528527825602976496083892095302199220118541201244020115591840682553222351667188647255217388892,69726994851540753273160669599763408465847046903343237713565313288564267675695986271388376261365710285,45284906334190139499858747728132909915899587627496937820002472882695957064926786029590508630204554430061220019804943463595470,8511596051213470725138587300572840760505487201510112551157037315098036142982805104016984081808847,8511596051213470725138587300491955982584120890280791570337077785360051649672093567492454910901712,69726994851540753758827892656195676195715335897925976572713121623194950755352278371945581214026546642,8511596051213470725144920122272612471207079917723655352649369932211912091615010479899602262801877,8511596058176542736618199526040252216368038573477797039583433440508641995599585059120512745192918,172635677632756224154720546895201287581174026503228927890907885102164775587736317733888713718077599388171919041330953417471933915,571203542124207261396224141513080410114977561091480479430978877696605511558970735943606817299385618120159,571203541823821841861428282762045851087616904840745986890765975173766332100924667475605850689369626754528,1952132100338635982799427049695115885748220558313607398068358633548587981175573987527191536968381191874004651476531395526432275938787,1039013190695334285147916908002631718090434691380096498934832750532832776773170513057704689124,65538411529135663139678823520428849371818659413236085952813767017626627742929595485272538686877039348351533956581,18824324462786328761422470980058599,65538411529140311481398409500500114198061344531421681418090431206026181547727344200569887513070290132822202105320,689911107585615237603872609600722494902830941546958048933845546735332576307274750654414028688389235129833,34401264526974030852446775298768362,951961242420418330240550380328480905810962582680173186456543732848105581265557363138850604681500117024235,34400779250851853524535127854824940,10000225169258535612479960714618666933159366373106567571428659974452194391592349982183995470915720228670389741,379282642461101435590131489431715677898135755745417275962219206059948201104591512050311687797924271824602225008819694,65538411529140037741297609574953759836890138856423308481243438020864978633847583046423283325301754094483016891887,46299150691052421336685972831019980212174774871266757319606836677239770642650330979590474223244661622012880469488,1166976737669487534452607815361801126142741432457938399867543225240626226719416018895428966310552382062065,24502874150370311997626827445583346,28559851256788653135971104265879027,6972925703717403010534499394327945022516460398013121574211203917282980881867151858270385703515025787192458740,37682762693103032200595620033398127861065243206720905913622104027452790717953528024632107890960693130092717784382014817943029,371650874001735457439048991792214037067158153795246474357576757777537770536378128504977264418592977369578487815960922681984007670,5618992085480499250015674252658654852467085979219773218135590138651605551721140785614721306890960393113632092796513009143,1414231471250241600161290819619677750266467666764802113938184874912766445687599151474814943031586185487272915814861292707134664982008,4679299414620748630384598077157126304767398361418380267277743943673372149859072314202693081434737619557793273,3386917733286234693506387776170526676153434575994903382085679031572452601507364346,28640000446691407926737212919954940,115932800009550845462467763862202811968750262925583747793337027229091951361413875002971099081715334653,8511596051213470725138587300491955980977133806164493586351648225914020237256014774057752200330750,8511596051213470725138587300491955980977084766307185877908180758809151427362138974405842325061119]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3646232735618213164765275811389888977224563266768870968591419758409123658642288552478652752375141566517005946270958477824533331815100937584730794706144516437265206487202930017619296650076480437932175222000324747873864330282068492677288493606412804048945357892353069893411204802435213136392697795714720713606110391144640791667905493892353324096933768722686509631656417172031143561579903795824017107987136199972382438005543595518418875866973572140169416593205228020427626888045671823515734839532855999097256275355826589169176136877977234421418337010486941346378909331126612110383010529127387865781748259072952091085702197236919772281941658460722499594898794279399703913001030063822731203194531225128377006583309282923349705228670608334994178572382628857707576360260026879947430045222675952770883274632364128882139935453373425506095662710248135071461228902997396619995353300448776832936589090013794327566357591491771924984726426660739435104993174744695895376551622173997017869171724747656573345250864758476730177446536173359355091096644536781557012551814130871880953915679784676430940419636360572913091927444717055285232856749797087674709652511797468830641531888073991514505097432296928172403986630709341528909965519304079402430876906507098970721575592998117279774570723997207805939927739431626781130489676001540938059815963450886449863649606549083913458445817188006517051638222635120071599976707768680084384585949270022779423168192887001957208528044675908527606345672696660009447951372903596211043290078668905901218977826270961065207065324355623181068208514220395869057370192690285222821021999112156714083672102077338084207948236172644881049398572703795691610219590389542553842506202936581617373209774602742726528148866979586141420919161258722267751598877451275077782927475779166428888425274257798505524991459515785375162523629905219076445046715708069285455908496219184864164507975460404223730931635329102506935613857616725766327010270766136983516903925112746785366346464595731949742013609302650967395575956012855787635353249752176057234362575795720541183071591151023774508272191870208919357699569988194137791141514393826386403358664988258685834290075731694866634385317465012339365587880356275763418215740044710493263768324762260530141800608834293907706860726052877112299217762600942032334946529236393739400352248763066389474706925526901410123041094550966785597899270401387048004106577487068112291523082303516494653997664580780812748421161634846852932366930644848159578385715098380902083369241720243011625638349503883619631452453639670253594280678295398404104022841406931062460938007661982373235480475098599272937751306127279196123856505712233471344497914552638204588664033514498531324759438373021098401694560986611716143299634473710200842752165298214942074992698184226599115675904351890840900680856035972715437347846735649134372735661717831320013371983842788520822322340906635420249831172263059911875699326396293337625588153419262378541189862567969156807911101666893952752869973112)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8511596051213470917825670490258261254359438917141475143330935431265710519081091944045193724018177,571203541823821841861306836304460641296087894221500954333023043443895540744296099998679320522460338699778,571203541823821851809350086737505151701130597970183103243092448867446114413742913442051715032011723881988,8511596054197835428534142280730261764824295382742482682777210942264851942178700401502420415397381,8511596054197714011728378172663329298455118912810817532349770183544773703903091719984595089866246,69726994851540753151847622594310849000569963111391569789472654857683461488481188006585335815633747464,7780118508980313275455553883397085040008871224643234374678960648288296316533143505410429253402218642261786122,69446386386874329200802720382317529164979861971420903715625379171240511856752484186872802013692880774033825709581,4679299414620748630384597895002262218669339089386031527046837603246654940926662743416038371485214128719642126,8511596051213470947481111199104897159159490624944282209404376584297440311024044678897998189673999,68544546035087536803249568098905211879990389288541886716911500759101332610447355503670731217830293126273950662161,8511596051213470725138587300559360787171593104580615979067426935023168495999711695435327969803794,4679299417628318566558097057584905727453830956206482898912588327482325519135159288123999376769917170661572121,949721497678240526029143020409373398359145728075253801782120910910602100893071056425434015796030467063322,1021393329427930260768316980579017145219714761392064850302337262868372714387496038300070104079179341479452,949721497678260897882758042406870401085190336216273136412857301196969725650922084244497591624821844852254,63734730825566726352531915317214692512394471418754891044970394292326701501111186130741542564098784773390689484320,1023633074170128436831153637665629393600972214573200749790999405666300894326762966811591631494022976093731,8367254154673771582427925975359656873207190021654069746179304881782729782698045432447301614431816639089589796,571203541823821856781975366806551032920290745181954962641877227490649721425366412074240206337928903900713,69726994851540754366134251334770530109347391417602251272533683765138569499123757607330182977147747884,8511596051213470725138587300491955979771685049737006939244541759848377553439427757248620487884334,571203541990708071650863623009963037864974795594737184940224306920485071799633911723771485066798500527669,30506011840789042396678704749788727,4679299414620748528527825602976496083450450945744721040288871993904485111472161332452604565845468263231897153,18418250380649432011517205115321925,1219691643706588112380994861253014789602886,2572472058110471574152593150819267959145289876191751501773397595529848117633856896515953762326710519499882747730046598727,69726994851540752180342721479390111945085747427748848492867813088723134221996664683955984136939880013,14185327923602138910280068286489761595503771692047320274980241489922284896658619884284338856115790,2572472061267059687874761587398116000175819701773341565281997712374455125080423689901990714324837317975573311657737305682,37682762693103633519243477016170510527488733056243892070796279818807436808065382170370755584101368665811016381898520856215127,3001022965950300001801122266713,1666189306274700351738155633424217936084574,2308629783217860725039893549370041953435232,790699620983616427080718078148296009734191764036600081668216458709259440118039273481984888567181896433250,2824649826625587333360740768346900105218909813675053030569340377547934333405611913498001274310898975924066837400553373295,1039013189845394375627268957579584470186973272672974479888249726544015579820724552468076281467,35038538817943540963787600936232461733051266914741426780761023389300457151277929354319740536368773925995063998409091401760385,8511596051213470725138587300491955979771685049737006939244543754015157185565811597607625048571787,571203541823821846337823077673182062753778774910800242445421689294680718600682969993232165685829333794756,4679299416261286863554290713123088043138141180299730955399364278244654729464374399968825770030471423736266703,83086567542028947580401563312352706546,52175931985692644917952965770196144009789481682977751520196643691696937419116925291141269136467007534006498671379136846141000287791848693540095761956863]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 286492644447004543238216619139607309323482801258564533225594734598040580829362641452016504598321070885048565390312662696342720155982672585706338083675076431167931626896898380169978470800244294407460171479480246710176755082199336145566508644837542763110586696174888975184398070633757221477810971790798884715071132962781196184379485175718498694834280209429661240405507876917996558815195117351663100157777052744899512824231450963111008119572203705716747625287919808730708844492988923016287230945681092946875722719584590843219543475510855721283391878593398122430191846987154980733930137755790346058669559175138195633655748180428305488663349570413012826785973968465190313411782800015762380823888261909957246306607133960956042265954550176672941897523415485392168213814432593329219181789371139263340252442574216424244068198729668684376657777718806116666898504096018024668687786424972457582109421319442279175449504416859020276588727383726310148454957625064407781339891554490093662853928130173019821885949510268711423635806248156299397625199892143728011887564605170165219144662345042449941581585642310094136513583307362157825988253964570295822113441339109174758753124063184454717046794628242660530687161580197936761162237523560535328947126559414976637131334448691520608825865721609079272929733026482461315382182723900989634190014884616666001023518122069545101633289662444672248031402730958687451732382664631189684545264594899466261963400965218202227600092313066548602036842118644169476111570910576336213136673835651861902447940423559205976303998781248170546516194402235929119948995226705995872830263038147364702370627500867966513163223361652852067646689647387528086114282769377794107200589785956087923068189458333628722357341640813590879700646174624065805138408310535203110884994692983222458461780912809012652187122327597853969907779696075623988818502890170984484574877559976293002247439994035092770167877417439655274058108340758941617368056564382936538356994127681172603055378374765796284449441280674943558528618562398000970691860729677311053520658247763359457613487724197001352694554504513770007283583889878120600624590805815388825198710839454343506049489166826051646972371248601916451379500441413688941854408496758250746731208685624326470207216091759920586785618192615859451011067966992366633686277052978119170224566817848587363877553446873812730571368315079770585932211840752769329559984813034455041315180954654182531654470862052728812995164424276011706124951554739725826302102895446862453563592563950944874219537987904300129792382069255464128517174304354305575820662275555513165348240684815459141189828377553626363847621545890371201433371567713753083013728913415090151678808542637983442154407437257548281012759712158961522312521858312824112186603666363162023978790181513364031971474559458511094349750889380343488782768114220424396312671844116189318300986546573156754428737194665186413897170262346128797617267797089152637071272667710174252582737444480922284870636158966955901254423633456635386516576093038312977214597522618938808410512815506234813914929591098701204154746241855548787001809368422)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126832664776049118118563105173289119895870760824337705064483609197264575264432164301816270]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 463 s24 16384 (Replay.Compact.unpack 463 16384 408119511386016137605766341654994511089065363889177236307585630516320767568576128523334028976691548253220258541761211333752714092310901099082234077542327382441893836354708448707461801437101023180642758641927578898561362243337516837933927288161606212497068682995721815733594230570535416610777437278316005715791415843618125229741749349044241325247246477028304701825848467734169323126486953567327353016259168260476697179398696779187279151849776999166233487223678659682768492090628011665685075329580925829681716750053561089268709514862588560693310159148272054010007123837029354902359060898963932790839685981186317610144472984874866815582088055710753240252512772940717934489973865160588853119267549500828304225406717406545414028995339517942486090592177675639886742411014067800568765666599968616407799826281041700418037896495930803637994742551266366921615573086289936816318461495532282779720774917795661986733632538809584867608601926944642467276275044532687546289456728743910279349900386931753251126570819463327435117998192152652346085012747237662352142659339279894284118484888050157283427137793572897132145497048605642851242446371650325155940645336430597310514746517608720479172813258866233619570646510828183369844614113051200576640489497201041222541841837165471085989409344304887102521235396957797830223982225538249240867126326960833322053682213730677683910641044863877667599757769560413495875076293966459662141019540912494464928865288000417286607347887943412106107822950454143862538484480550517111698334003188884937211820954031688176285481932593932764363182343467881309124032626670722159338170104940297794289570801336465813924900572055074484305909466018157640901519604954378226178425249759634433779633796902079319126263346697368659254776799272025477842980596363740629794980674768507232592192454872709872118858621983756819051545855533491164367791582119407077843414901183918831115727943311950744799066482738363483291436778823212827731915329065199512073881064007004818290845232182535891146348436760297083148170408261162160813980286214517128050771846840768435800071394718277920921663890592444558310322585867186714656207973489922172999146786484195486043437645245640529313820267856157029626933425220415622566705910355876252292647309224220619090933743888986559579545905561670642937054665266093765123958713620721189291763473959535446743096528715222103176488819252380891387636051358617266581725131331612627402593561043286006739493278046189324661013789335176117329311135577178850095281867929413103546638219144414001237159114725)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823140116623157146188987723305146690059515359034249790619656 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16846
  rw [show get s25 16846 = 61514547649963748823140116623157146188987723305146690059515359034249790619656 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823140116623157146188987723305146690059515359034249790619656)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823140116623157146188987723305146690059515359034249790619656 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823140116623157146188987723305146690059515359034249790619656 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
