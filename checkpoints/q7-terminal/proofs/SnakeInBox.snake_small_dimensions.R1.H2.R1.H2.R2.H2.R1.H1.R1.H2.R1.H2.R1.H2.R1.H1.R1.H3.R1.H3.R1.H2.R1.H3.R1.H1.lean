import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 4374807) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 53332286906393) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 61027123585063)) (.fork (leaf 96210421866511) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 100609005248535)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4309319))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (leaf 62129454063689))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4309327))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 62128917192777))) (.fork (.fork (leaf 831958574674831012416107118608) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 4391251)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327672045637) (leaf 64327672045589)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4391253) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (leaf 4243805))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 62129454243881)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975260727) (leaf 70927023808631)) (.fork (leaf 66528306077785) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 69827243729007) (leaf 69827243728959)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69826975227999)) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 110512261177481))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 114912455172233)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 134704470073493) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 99517413531813) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4555173) (leaf 1044890913106860332580175134758)) (.fork (leaf 4456871) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 131403384971407) (leaf 131404458745999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 101716973625397))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 101717107859511))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 106115691389111) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4522425) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 141300197744825)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197728441) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 118210990497927))) (.fork (.fork (leaf 119311441666247) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119310502109321) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 132507191877839) (leaf 4489679)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605361377491) (leaf 121510330671189))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766861))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (leaf 131407143526567))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 141304224768221)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224686273) (.fork (leaf 1267728283084220674326203465856) (leaf 4424193))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 110, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 100617058443311))) (.fork (.fork (leaf 99517815234611) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 14227767307))) (.fork (.fork (leaf 16107044875) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13690830883) (leaf 13825064995)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912449571)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 105565196386356) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 138551351017536)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13690830915)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 138551887888456) (leaf 113263388508236))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 138552290541646)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138554572243056))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (.fork (leaf 3678219) (leaf 3678347)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 33354285072))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2891923)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (.fork (leaf 31609520152) (leaf 32549044248)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 42 1 (by decide)),(endpointC h 11 0 49 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 18859081782) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 18859163712)) (.fork (leaf 19932905536) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23691001920)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 27717533760) (leaf 30133452864)) (.fork (leaf 30938759232) (.fork (leaf 31609847872) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 62 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 13 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3530947))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4169923)) (.fork (leaf 19932971080) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 28925558856)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 19933003852))) (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 34160083020) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 21543698518) (leaf 22080569430)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25704661104) (leaf 26912620656)) (.fork (leaf 28791668848) (leaf 29328539760))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 33355071600) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 28791767164))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 4374807) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 53332286906393) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 61027123585063)) (.fork (leaf 96210421866511) (leaf 96214716899367))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 4309295)) (.fork (leaf 4374831) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 62126769446957))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 4374835) (.fork (leaf 762625470141591779518863147028) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 100609005248535)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 35738356228151) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 48933972287557) (leaf 4227397)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 4260167) (leaf 4309319))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (leaf 62129454063689))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4309327))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 62128917192777))) (.fork (.fork (leaf 831958574674831012416107118608) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 836910939368709853920291733522) (leaf 4391251)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327672045637) (leaf 64327672045589)) (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4391253) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 51133398278171) (.fork (leaf 67626206978075) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 861672762837914890463374573596) (leaf 4243805))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 53332689936415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328209031237)) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 62129454243881)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 70926621089897) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))))) (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 65428660183123) (leaf 66528306159701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 69826975260727) (leaf 70927023808631)) (.fork (leaf 66528306077785) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 69827243729007) (leaf 69827243728959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69826975227999)) (.fork (leaf 69826975227967) (leaf 69826975096895))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))))) (.fork (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 110512261177481))) (.fork (.fork (leaf 970605443289509498214958530568) (leaf 114912455172233)) (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 134704470073493) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 99517413531813) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4555173) (leaf 1044890913106860332580175134758)) (.fork (leaf 4456871) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 97318390292525) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 131403384971407) (leaf 131404458745999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 1064700371882249584611865968782) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 101716973625397))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 101717107859511))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 106115691389111) (leaf 106115288719541))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4522425) (leaf 138001260044443)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 141300197744825)))))) (.fork (.fork (.fork (.fork (leaf 141300197728441) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 118210990497927))) (.fork (.fork (leaf 119311441666247) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119310502109321) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649)) (.fork (leaf 4473289) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4587981) (leaf 131405532717199)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 132507191877839) (leaf 4489679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605361377491) (leaf 121510330671189))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 139103053766861))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053652125) (leaf 4563499))) (.fork (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (leaf 131407143526567))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224686273) (.fork (leaf 1267728283084220674326203465856) (leaf 4424193))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 100617058443311))) (.fork (.fork (leaf 99517815234611) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13825064971) (leaf 14227767307))) (.fork (.fork (leaf 16107044875) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13422362659))) (.fork (.fork (leaf 13690830883) (leaf 13825064995)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912449571)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 105565196386356) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 138551351017536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13690830915)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 131954818023496)) (.fork (leaf 138551887888456) (leaf 113263388508236))) (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 138552290541646)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138554572243056))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (.fork (leaf 3678219) (leaf 3678347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 33354285072))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2891923)))))) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) (.fork (.fork (.fork (leaf 4071571) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26911899672) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (.fork (leaf 31609520152) (leaf 32549044248)) (.fork (leaf 33354350616) (.fork (leaf 34159656984) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027)))))) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 25704169524) (leaf 26912129076))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (.fork (leaf 18859081782) (leaf 19932823606)))))) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 18859163712)) (.fork (leaf 19932905536) (leaf 20335558720))) (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23691001920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25704267840) (leaf 26912227392))) (.fork (.fork (leaf 27717533760) (leaf 30133452864)) (.fork (leaf 30938759232) (.fork (leaf 31609847872) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))))) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3530947))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491))))) (.fork (.fork (.fork (leaf 4071619) (leaf 4169923)) (.fork (leaf 19932971080) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 28925558856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 19933003852))) (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652))) (.fork (.fork (leaf 34160083020) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886)))))) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 30133616724)) (.fork (leaf 33354842196) (.fork (leaf 21543698518) (leaf 22080569430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20335951984))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25704661104) (leaf 26912620656)) (.fork (leaf 28791668848) (leaf 29328539760))) (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 33355071600) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 19933397116) (leaf 20336050300)) (.fork (leaf 20738703484) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 23691493500) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 28791767164))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30133944444) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172600616895098206425089,1862084285640941804983915515910,2416720113589386319141960028169,244597423605448176702958263867608043535,25828090138671026999312,244597423605448176703030374238472605713,249914984625695158228834904699001540627,15659842670925289361162544214577173,38133366582021425159386365506031639,186104251986539797038821883895200616473,22717804197570936019325552790081563,42512821916204311943080085215842336,4536095224758256227553485590561,32886730854116157514563312765433374896712696565797,36348583891762914624401709066096680,329669314529127012267222960764056244266,249914984625695158228618696732784169009,32453915510862602284106597832069170,43567269502090665129625028923592756,20771653696034759424101890259423286,196739373710084838569004015051107209275,79197605949,3169205089899514502266808700990,140940972095,145237708864,143085244481,110339657795,3644650234838908657026756776004,35421207669742643482694,3644650234838908665822849798215,41216362200273177183272971102195786,35569088025425112076365,42269670743487100654289191162679375,149531234384,129667010641,146314006610,139865002067,212692057414605377573633345066795798613,140938743894,3347527697054309484932488564823,3644632100508856551023087980634,30506011848043778176203174583111773,232140323415797669238149218,249914984615784381850534671952799076499,187405197771446109934424228,212692057929625910616795628322530791595,329668097554835392535778668967513034924,233962301564954213651349200758264303789,6154882267793533346930356730734165266135311712500276596912,212692057483891333409445156183183167665,90622022754600012317877086656931231395634272833715,162180745131974368052331511499049046200,3169281252668872079474821173436,196739374274607258476056057037340283071,20771574467875786934626448950464705,19797345269583599251689457998794952,212692057335377215059369014069516308682,24015492156778941549673108508283086,19229546761166655046053559698624721,24015492156778941693797094019338450,408123901838427410450702365804367004885924877023000289187528446166,1644360053834124851057981014944967000494296,34875270668782548443974597284422542870173432165276934739937297107426159646313512277074157931521788546005596213507,15057344066659506058239778431740601619632529891901665924916230742126614857191702761768,20528096378630978767029331365859628,35537218124943994551041024373494063,162181475219470175152569332468890636613,164836198792069890709839745405337473389,196739374185455023761037313553412002187,24738784345814193027229246703549777855386970122709555681093994359570928040,24016036828635119678110564402598314,265862232723678548598829126245079847340,20528264717921630841987060077302195,24015571433298488652639064568369595,196735561181581219780415100482062914009,64679164353732448945081429861518150346179099496952,3169205088866370713557492830713,1355807252825593719805491296238187505422843,19447605655596720076830460248667609562705465855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1144458950834486978429500216676944669049592932800461986845184609487584517035804925967508174707110557422858632443830731570782136368993659198262331047130527161962508788981914723050602756597768820261395399065020348057922984462049146218324998125099696340998215355555089858348529251514672002444210009360242589882179492450505893832008080159578318118026203177517973281648959999891000920356762683559847577739028943579626112668204010234870782019381626571045711071771649313726366822661962828024275356333031442612932820705490149315287906166300271865316427445576806268656915472827051521159661251684163508021140229568037432059977869321933107761432247272484394446515107442176308909897911062867440443150474682634110195893875953919061667502644094763958152341385302943570991783068090103333640089829251101654246083140925666551068998973402061624185156172212203141985845841388190975250056763987172735936213752082031770470358623836555912390108620310014019682122966178182425800681311732573214123433573527982616851428005444859713843863142122634470712172507146269059949056410606782559061114653643196600940051966537984386073915884792490349908325981701206473023533252870873262031275843288045153964957676432715182917802692757109935938107772335377474785318341377124933673487835823102512455982769011612149274871458615557498223004033919348817376842766931285810535873778705705297640483865581194870741339634093211705629542608085523745382823738410324107094259897203868369712203589061905271561428536380633373437711946658912904206176728605381455183087934976754794685279306838810104391877269620255843618731454621995884028808435079349983829044524723809785120215363336547599378344878022936558848526227815422674858272025956348236667665438514170352880198914014852175748746012290736963484640521673659554521835801139199650771548063961905341653311905153844972225043090351547535622441125251739635943384275482646073490208365685432842551835530966021735447361001081498372254835568127327547129275833552263550922566566509014646704154744785461048931353046657785199902517330547160096576083259640984443222601039020664788722313581287879461130064616656041679884498071176343567105498207045682095563860929252773942500459527254373405133041073468401004623717217596454649858685674286313664145685218730551453897412839019974121567706961995238536557589782543295572550237935524071794346905942215352048779533429125947720222161689266637186447936519497709203182933809089028414294461243461745873424180500580897561337009477363728117086809793013461503597563246624905899716568794432295086419009748066778545438415036178754990881712301615792154678234474995624584975802530365267056092032179265055298239807384370817785486563799164506957983218312182423977039806935097716643492390982991686617682144338300536713556733608811387226641976657286075515831354767291907518914218868277484557285906717182431915530517429691315798382109247376538761781682326544300310199681338159523440403958541808538955902019954595805013016709980941904938565563740404418834239589311190510972036100105929559516742700948001429665223323916135923465662314848186598398674569336511126083113197477056678294893164584601637812294402331590538638735192438765550549331346119809311666160755677876192078)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [186104252075671479867369263687937561159,43162096766047774152942870219264584,186104251986539797038821883895201075785,751328401830199965595201289394025873053751355124290184,43242750948432238402841872903017099,253903155380969617994779996593158066829,29858083935000943687662457752916886,13684579649413486647574075705744606688312087806393532282409980962360875345480119535776983083488151,12883584499006598402085965297358415563744157691311745968815879441523629925417020131192803011171224,3723878398533908730527130325915,2700651024622331155700554224772946803037085,297767842154862020708585894520412967840,212690516010896621932307325074059301795,265862395022569459364472591800288678821,32454242362093741088905258800255912,2911758290802637286683556647849,2341300877963929563555027474510490168103850,25962752089568706389893164498195372,36378521466613897370965001848433014366796024757477339900591652496770556863251854338143470993869678135365209265070,4912455596463784758257670165424,233962301564954213651421275946368668594,25962682735907564155164629111149492,37321971159045143031472553543996342,4437082994599965164110731023287,4110437837255041403330700768304706416847562531439714832612663987056695892899395499396792424299307058143007673,2341300881777161219535163002771723456517050,244597424051106590845695162835050861500,244597423595537402833829644264231375805,41657524977320113908159717963498964063937754141633,122047429718497046194311240301905140033911867413446,32453915510862602248077768600818631,42594189297145527381072347183256521,35374632025900666463176820036080587,127618220568187833417452039377167061966,4912455596463820795857493038031,329669314529129430118844100839923422161,18590674860607780028485163918530187619948258836983427588518131237423623255237169100785404837204946,329669314529127012267078770800868201427,200727545010123037155373195676716569556,206045106198739534249954757431967028182,160191122265759653997735013575931204570,40242836246231324181125711494943708,1312285673601271479247810171397950893986782,2552287151228152604186030267268233699848621077491109077581044145291305429514866757603501369625376595619051605130286830575,41945152189828673927506035142104048,15416493383062681441518940687438834,372204367044940739490769006057225262069,10544766670265815057580245487241964792448763014180277588983,24016036850396227171037260188619769,1301374700080362228666358852556728514122751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 285955102669727778725165095501259854835447141219125456706075504214980550201083659212325919294996502919527328924424802300352894057542894534886994890713173772490737861707347547064277828493127493815003832026791146399599956754797628409296436974736398823086672847466170331193632784181074300970952128028079445376276947583887905501056296791714887298138474404735835383724998936603179232632586271757706578957436769220205114493156079746364564855096108847129073278224560364699398578591987231075559906555067403318145669030279504351450812306699417811524645451003775620794270050708744500012863580248797546310171403008814396475984504639052168219008130315584546958620678369564668471278581546633936647584212154199187071941633501644860105883137615334034290637397000396568972368198542284478833200275003815793032613362772382959087926929489085817550447580986977157801586893963690189580580988504207105995434485340584700769125912123295618203529498419932876151663456462997426052977729313281323374136927280791778926542256941336723218806910856841255339466686516847982323543873700834830667932067600116786586111294060944223840523025421473895063546173237806640184472343553531239040386539979355771725156166996565588341664090242097654190427450324198374555405980843595298700072145124891121251974312688149805318179404873387550179552862410938066607344637286453649443013290583937089592409476597417185655650878513292543192616790379642539750746574983077145003302494692677717549501359256278055888053615005441102636042144887141871370612643418852689834264283242819372963643625908666608693163418005428483358165054986556944855208425669852814790436271475413181759828151353952888378159856319518105156164652498857637685736487209144341775741516004129461861071201188897724833384117637040224745844599063114105827160387798883522309341410272426949919192722009836789521235564977565850156751961630781084783057979132469326263098443760777505259922401473026164986995724623430832592885124366500800820938476201234847836990750308871985793384601606199656194819237526448302337687923425713307659561886277105005439056901365391778750471216971944064757443066138226205808677905928307389662728546708103930841661984444474291025993937770390304982671979895299858445240720652906674107900207803839651639310173096469272776126932997991816616879778603746675277488008237854016913159334455500068800868907457923673095798939773614243022305738193327020110421208111461199014916461601799569765736477379633547125896575042513867273570094318277669861234970249461484776952804478463227112295545498312650848862274344467639577621712744192067528649070673470596039946229027943556254179044566802363051045922966843358269576058899716096087084745389711661965498146305840620049939268446949750055172413095051298714304326463712076310230802326542315767275450663664662029609123899468702066170165214108133677003671054418021246148406516092994833421273626707511275395878572869455556643636646669579708965518953448504471492209845808293019503853748134894566377938239683420654802783690569976535723226304741324303448074499170113541872055722050220)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [48414869516792062014364617241149756825906891234980451616035871,209166600646522344594740256,3268289863133308068728265839666,40242687689799242288995239051301941,914780033428878536263248119037070944769079,70159840193215052081259622891976127855968047797328,159519692467025821451053476076013229141,18323676481117666268185786205258993605622920771688845992274751036445845789514589032032534576338007,24502874186638529578146048844829786,159519692467025821451359720850674422876,11280364530980378038400388012060403033425221266563219854431,200727545010068635050768679594824766560,233962301564954213651421278145123488866,24503042583965443603043527318377571,30506011848043777671793419247850596,233962302485982816232872466982086415461,252696046846151012746269799,200727545178486508832921899181491557481,93546854880940181901302543854556735544248930931822,2674044785497858175912212894834,904031575804392245143645056591249485087655456158094452,253903155380969617994779963607809234037,1644360053834124834132871930343378427253880,1341494795064566258883899933265745061764940935731877164101440607977330253328815235,110356576607101797108096338200095887757124739273885,24015571422417713554258430401975456,4242426617516028233259521359830594948437713725118975841476,30506011848043777960030392468935878,289791419692923541869961864077247124684,30506011848043778158188776342066383,32453915510862602248077768600622288,25962752096817538833002882751960275,42837340469862738669863241236419813,43486615319706200879726026239841512,18290301695617949012738341259672703435424169432725064817608289429227536629194625721763995083445485,18423800885363005892888030116308300442586838465372355615729979529716425362055915756140430213879022,43812262964150707576747827131454703,45110337178784414483880451213759728,44461359499843887198057040104985841,45110475893359959425771834543510771,138791064820,138790016245,138790278390,138790802679,138791851256,138791982329,138792113402,138793686267,41944676733798531495709248820712700,41944914447302065171209562179835133,139866313982,42269195287456958222492404841288959,42269433000960491897992718200411392,145238627585,18056678101627552507886408491987799591297582706394264396031370835468068323792008963279664315471106,146312434948,18190177291372609388036097348623396598460251739041555194153060935956957056653298997656099445904645,140937762054,140938351879,140939400456,42593713841115384949275560861865225,142012093706,142012290315,142013076748,142013142285,142013338894,142013404431,142014453008,42918232394773811676058716882441489,42918707850803954107855503203833106,143087670547,143085311252,143087146261,143086884118,143085180183,143086753048,43242988661935772078342186262140185,144159773978,144159053083,144159970588,144159905053,144158987550,144159577375,144160363808,147385390369,147386045730,147387094307,148457952548,148461098277,148459918630,18457175670862723148335475061894590612785589804336136790396441136934734522375879066408969706771751,44867007691916920606535985130706216,149531694377,150607009066,150605436203,18724174050352836908634852775165784627110927869630718386639821337912511988098459135161839967638828,41864200768830801872999792976762157,43812183745658419133560577319638318,146230658288971620890431637675098117423,43812342201985809133755960339600688,44461379309302662587322272380753201,19148456740462739700920832449975602,44217990394058842542234905365321011,159526507950930367488157768059916391732,167501875925639862725580610421598852405,45435014256477161523720047385777462,25963197756440607443559670334100791,40242836246231619887554211526120760,37159692081219635016118158491751737,2931508511770125558515583161658,2931578632419250345192301827387,29857420399139886651724736125900092,37322020676646271670718814619047229,32291636424574613711617968346076478,3169281252668908119266956416319,3169281252668872081673844430144,4437086614293784211702045218113,4437010451524426632295009490242,3723878398533908730527935632707,3723878398533872701730916668740,3723878398533908756916214699333,5070913132336882697304813868358,3723869935610413541557664486727,3723878398533908756920510715208,3644650234838872628229737813321,3327718237245794467389037352266,216680227991626147812073671582868936011,4516285764802221305012859180364,4516285765982939033117443495245,4516285765982939033116906624334,4912455596463784758257938601295,29856974740725743914825768683083088,3307908780684068547398021354833,3307908780684086572792720856402,2753282622960706511864854680915,216680227991626147811965585191812044116,2733473164185317259833700914517,4357848779192263241168394655062,2931567749578026538715247285591,2931509719957967308410813945176,3248480404358026903089242707289,3248480404358026903088705836378,3446574989898129970780940670299,4516266421989107470946063881564,215350837716757361802056450171237143901,4575714142308998702819847902558,4912455596463820795851050587487,4912437462133768681051288769888,3882421773158037992859834127713,4833217761362263787724288038242,3684259480983130226464554358115,4437086614293820249295157204324,3169281252668908119269104424293,3644650234838908665829293299046,3644650234838908665829292250471,3307908780684086572792722691432,2674006099871630507778622297449,2931567749577900431328611145066,2931567749578026538715785074027,2931567749578026538715784156524,2931567748397308810611199841645,3248480404358026903089244673390,3248461060364195340917863093615,3248480403177309174984658392432,3248480404357900795702069695857,280485769175771769356346497237945357682,24014927634359034497631122274653555,25962603507745050016945417319617908,3644649025913053013600563107189,24015492156778941549673108507727222,40242687689799242252902669551703415,24015571433298488742719854550979960,24015571433298488598595869039924601,36348613544294680262278551577204090,3169272794910591342927906903419,29856964829951874714095794441852284,40242836246231324739633639013782909,2931530272877618485211369182590,24015403004544226530929624579446143,30506011848043778176238358955201920,30506001937267399876005612752737665,29856964829951874786206165306414466,4110410960317734772110938908356889623989215963151114035068247363834811238613639194082553167343772290387121539,1287202962678927056298359362745851655836206944544626052,4293931171565119983620664554973974117118688751235811104033133923577201836289631909004478334345493761541379462,30506011848043777960030392737830279,4549711394572603867728902718383357571207632265,47489407342369669460075766466315922644794980120287851894405381036712662415,26611551472501989533895802172478885,422939669739215822077570488115345992164028690245700814813132232121,168166895819342624697683112634161567171,20329902277099408864235718335214053173911152782539468376730660835770971599029481544772337411304770144927482626523820166583774,173989520256844810300184471559724106234614253097575812948349569164811164456557823144291697120404927274527250624332861172678235647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 24786460560050485870978191431574605388795514933363428916096583889629054732795739043251557996983952075611049073061966873265760960870397172333793560411186978876136243953481075857794040708846413055651017121919007600965646661513171100150171191484502119848638618050530431422366037817114565888270685428993705100012252059678235307091490751406888312390656665430287589558115442401964069904947238027503900209379789776629311699941093831587491407543615686203586577773451495589204381726844147845612804629444839190664281186318326973573548140448124428157470613597140150387805313120535347411073227370635772006185448366459580990118922877527859551727467700188481048138659622719923315710524256895091551215788210490203876193503922138822588736621609071352569787021115278896193024382165000089854926112555384286510946072024041052602256746638427902854489118515543467430787083516124393728033860149589177482923928903296800096365205437042992379628230904913940590312148352118622712327904132397731780099189047969972779215298414087065621161277002530139895389376236410556604421631365078929009665976781638637400176155292460839470718287759941486643359920739477497289503431572217779568954477073011041359175725805711834703835836468286881567117462792615587940578404800097046140289682470083988274649642512670277022012923952847450196725853076373435890693522298683145677391376382900841014473351396965262034263375551964591463805142574377113390022159224888294703131884795762161396765857334314728340068292017666809401619332082380271711868592153871578959410891990191026711959475850082393795944120729488134198618122595847000064287317730929221278091510686914934450773204503979880306592408822861680750596180903852963085809352901549649635061722211547757735631297463572982167539800783748538771481143394228531761577635064936642649020959618782192247720179700597448423490757496078904736599033722203448870900049607531036639658621021204077699112974369072364508296697213547783100077557096525285242497672575258005184427934138653943892364354431156656369910383434087498103880329243007146901171441359401059859093793621820054314281667125076904792125347361142393831892351878952475970703979793965911715155627277121954052817392658922431251201282076119264796015207473768818522263478347087191212709907817941312195583392696892258649205689617415632367778605469804641586938602537787271409228714429678382914607609153346054517980242016436380025699359351118813024203800082943250677868693005427043989315553410696121025701828229791845885625545825361660784372068008603599294095781331234823477726945915730020915799586156789596757705362963694851004842861448399651340142738476763627713791198013481203765128900867845383826015990111951861758326589152194563519583967223635182858802727248865056856386314987214199219767831716571468763477808537970182080494725095260059357928649724174739753513616521254003751808635008673670919160658499640287563037372456734983396816234152645233468527310788044307789005212509537268590649497511414917843307959542199859076714793893395579122110656815746353891750211917207166966629320967588813132389283814512276177086975284223578099530358723300044103929240132557356442256191673835001263962157986918160457957657285959349159366019675848757269530838581263384320562838047047955172414871228136708694571682985107343920204216329602085791168292951364602398654565007034711270245529559741537800819775259162255070023634872068857756723195345847160638785886415133433725882366339120975604321361401750199225621457629100556020815714206322793716718558516855263395440902488702119249467904984432454352019340073629004161453225302430076152620895476376012941582706015450605816153900153789360442796888151701923506867429985579417308190068508000647147883595476)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [35374939035030261663501614721930831,30506011848043778176203183173146248,2896563935180329289225474785376220488996509,134471353372573996202513605735724408152606538602144,34238985495089327314007140776122022,36347989618887365047954577283880616,285803330275256584802972368094839117481,10544766670267242386942714080437423178983288814222006818474,36347989610424589072672802137446061,29856974740725743986936152702031539,149834151490505720667869785958201482907634681315235232625113662551946966281771753508795455589754967733,30506011840787714159041206554367716,233962301564917944548451073376853661428,36997244631460116396829827500611321,5531221893601067047596593882825090231511881497,244591987919657472651178308204752181054,127827311248868690298419191492089157233888970313565409753086169617857208233241089658689352,1484762178059136712309388905867018780776934723655472970,40242836246231324307301269732038475,212690516020761455292052988652118087501,353584951541336113086410922290035365711,4437086614293784194105561028432,150107557761844870193432628934201881278822848341418468869223991693607673824205314566270130683545491281,149835119494100614933509904188243084398020388915170545563210032785303229788824080966091488679770036051,36348613544293942338457013966608213,13470597561009150779875443102776468853170018134,110356576607101797108096338201424233487612941473624,153388433849019388079991382274878313326852602487758287523862647603222603323004378451105400449080072026,110356576607101798487359663146507944383646524544859,233962301564954217193286221088143972189,40242836246231619959666788665923422,904041075565377921909525143115272847847696676619229023,265862475865002155865607695309296113504,5578555771961151847015358610650986636480838178529569929899828409446338472347142430182524633665883447630169389086799927138,116933333969600480352114218839570596634801348810599,233962301564917944991317059540984764266,265862395022569459364706811967602956139,37159860451945310204367207345002349,212690516010896621932289288684243523438,25962752021863400093087530986477423,32453905642403350847595833979311984,24014927625896553688260121381279601,265862476172013705378482625205320030066,305742966938750860027394045231904462708,34887794776707664004217072038156149,341258444614200906683808091031364788934652587824748407,2931567749430452586125570873209,24015403004543931401038843735185274,196739779833653141571135832632496232315,36348613616830967308897256181634942,36348613616830967416983647238526848,1229681113385281961242185416453515096389520512080582039412575134502111264904761746963681057626286777800577,337644682622688423272967090107370575844,30506011840789780032247875438811110,36997412993724048735567014504175592,30506011848043777833923005833189353,37322139518890043049210806425491435,26449272401930183902095359579625453,212690516020836418285482280756957943790,124842704037978267851118769438177761608662075081430399275482955445982403502817850115069936,40242836246231619437187652528805874,2931530272730134617810258925557,124842521912769621689018370738623996903764577355789238137402838088568990480541112126773239,4912455596463820727671933409274,2931567750906282192812317612027,32453915510862602248077768600623100,3248480403915305045320213469182,1050914917489697399614301395292699713345535]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12451299093034597293726650180821904380713320772448975521638433168652832418989687615334027597685274170156673386493033228914862343996790274560962324948604200316237397431930318192747421372620788835260595254446953708752871134258504607611410028775731946538524884356667568853034239352071087207606679981672787026222852926960679848320417303290165148688647897463432863424942200498876839265665704260453485248049741098421528115195976393564864442966111494963125562245215230356861243740834508020928817116537556472555437692838363680425258471542396147472796378993709958230831016770026837385603049132362989157467824000490458238373692024433370938238428397011595355549715564153475184208088492463103368016159605189523101737808013482221714990899296243878230075353499153547729407863507304336004940020838993360405374925363102108578672131149424807384239648620665729515994947699205787243329735629085749549737628487993495077695048933560778588014513890075199881588450416406341535536419006286165404001080948068529408432087737240835652087502949565661561828797538301291783306725998655728458914931285097035975847357835459783884846241680107321887487713281822260270820455108997224628452025451784143712407302648216766340563188504804856813521834449056778576526233050592869802310971200226128423984767792303738499096833271869854310461686262213007645436503349714148759851240071225703231877039980703724506068175112744243722232521250770830125071865958483493518797420237653343010345017552719827580539060067860295508505992091804537679866996803863725368828672055807413395152585005051730306917831599468525886110672466123300064694797263440743019850632437887958443672746374726752513930717690058901534096860511185191017639744064658384506059938778242013663659881154463356694541527681939941478569800284439077188899339496318227652576659502656075837447799623833198257593313240870200176218091984375913517319504059800559034573476409617283112427599609863508067877345323646147602132457999738136595662361224046514847619089601209309179321971438201735397041368576045860348966463048566215403549120496975509979159026269059233670137265937606709083432261202163888969408580872891312386405891023817154105827279894715990998101265643497638628133203673030656364691370983746371304525422614382117130137938479163910186894266416094349018780580294849986969351305838151641654646610793237584097782725097095851193224695393716932189954491717717977727317941467832903152905764766090181400262554651384136792844890179538520057164260124971628554297417993717495319022591551779598134866239383628803826262233640701186458276931743473769648687947043560719767904426261566280747917899450783195041547746912006129509691164951850879346353132727889825809063160820011660260550442743007637810615340141393095932614195795720064418356771685123404555815225738177549356005588435124884814940952828356296453059686198640115789684320438335023792167732010292937292666784879365320225985319041615369966077555310995776921718006830137870318252493914631959654629087214568651276672050016005887438712347140448589648239679890842496330263946315495224411996370946469126247504158027349416594888884511853151764829505714798963850287354955687398557456546660692)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [200727545178486508242608070025156171779,40242836246231324307301269463537668,110356576607101798487468609130603525259917163534341,3723877189607836898926196955146,3248480404358008888690196355199,124841914806462582668932860774001279563690464436614773300861025528568730402643081194215555,5476929649892202222477537253508,397739251164516792961964168,19148842992262549350840910433327241,99062618250,446096283949101959950211213,353583896776798888393265819896591227023,8438462950027488275032746026440849,150107557733319901322698730391032760873634302194838043070023818351117190295628329249783828079576193170,52093929536524157819030,18057399227282872008254546786422963955571220129219306661384527552401059081566910094849654504134807,138253991962742876746046859520825104537,4293937892440185070416482108355246156749718501898258242119304290610991386047983737003756523551870802001500314,19148843016445345784024781799430301,86177519774,354245183993966258135752028319805184160,29856974723800044570495402229897377,244588336937369965121498335071832545442,26449272401930184010181749831211171,289791500574969112473386972039515609252,26611551483382321910427464744835237,1742442458415038590909604812374814252603559,249905249059174629048298761330619095211,3836087548218650282393803440915119821295818925,24015403000916416018380015402784945,40242836260739172444772137492322482,29856905399158139304706844298582196,25962752096817538851017280993007798,212686865177196978851373818865549482167,200727545634048443732645679314963470521,22124680549787531966599505094049096421189523646,40242687689799242252957645939316928,30506011840789780536655439535544513,24015403000916416018380011912566978,3169205089899388377286107470020,35374384433056663080426609337604294,627197160378266942151221216227291637137137629298511125646080889317443964950701919854542269080842239318216,360822198808969873828987433570462642211941747765352738281553474412257582169634554292028883617634090340886526892823202122279524557,5137999137818762790102804203333973091427431459213403141292695741414745292606950985258281637835537840519354574,3723877189608053087101741963472,24016086405474498940258565040117970,124841914806462582668932860774001279563690464436614773300861144375650271166987439207192787,24015403015424706445376282910922964,3723869935610413561348873787612,29856964829951874786206165037914333,24014927634359181999515119844038880,305742967166545125882749791263095396578,25962752021862366931282223063636196,353584464743682867896637870471059151077,1377018814961397298710094143134070100016189727008233702,11280538132163766671033091220603819863560642821651993860328,3723878398533908730527935535338,3644650234838872628229469378796,29856974723800044570455812294875373,196739779833647096794409754901029820655,30506011848043778176200975827376368,24014927625896258540359344638302450,244591987919674398055338741975812839670,206045106198746787804854419809362548984,25963197680277837977869680838187258,5137999137818762790102804203333973091427431459213403141292695741414739848089080250242865928693913752875145470,305741506674584039602324779197553580288,29856974740725743986867969826724097,350936555684355638941192705867319154947,337644682622688419878622027969315346693,354245183993957794326849152608494524679,24502874167286566609022247913330953,24014897915335315691232747059419403,24014917721167018437698118224189708,25962742176372263093370273354127629,212690516010915964745421141548668557583,22124680539817591831485038769703506774580435216,3723869935315211557992236620051,37321971167507476194809173950994709,149834151490505720667929071507890988799691549659559680833934536784095774250559955791807507112130615575,11280538133259982205459231384879482356524236259778277808408,212690516010925636152086164764332398873,29856974733472189069193388112517402,305741993452420571576293064305409399070,32689002921395632641715080909346901385372881898038893614646134302807529761,3307908780684068547398826662179,353583896776796470836774495817057769766,212690515951494842859830994535776786727,305742966938749651101484358611524524330,212686864563100137711684613937781184811,359053624936848659371366702,233962301564917944991317048532981881136,455767690506018993347860787,4912455596463262281318677256500,167502038204720104756529083238304880950,214359914857058392137957880771669435999326722814241347022960840908198082273684107466742075,25962752021862366931282220647487805,29856964820279139865504664390113599,196739779833645886687998519554443843905,5137999137818762790102804203333973091427431459213403141292695741816267601855153492945282960546875791821085003,29856964829951874587979611712690509,4152116482333012315984299498422194794631201527742987324631148590078294,233962301564917944548451073376585029975,233962301564954213651421278132237015385,204715715834672573900997489475398572378,29857420400348812579478538015906139,341258444614206373135644478900970740532382366043314528,30506011848043777960030392468412795,233962301564954213651421278145392122284,1000039293526147710891381805822190122927446285662992763081058203836002758926621058275319135902768187344725073419888156479910240542866809129376201,30506001937269170889537466087021014,3724005336778040008700868696535,233962301564954213651187057966533351896,15701036897462899443457835417573237702834264539,30506011848043777960050183677712860,30506011848043778122126993704917470,364510647805585944018357643098362139604552561770319257878059569097248556186728323666945442698666272888291448141748705,19898851687609868635405765881203803209875700396406882168785557415194882573835961287048966260765099745112274082521564685318805679918651877,3723877189607710771739761482215,4912455596463820795849171540457,51427927431538786951708513558991381703885110266587497952352754,23853846944154740722340333189536244,30994037522091017587401644041542134,40242806535669791036232736749165047,69453588510942876964813424214340862063016089403345339338909178108159571861564556813078655648021977592,26286993318060046896767398479763961,981873342138933371907235151074264588857644951395211770,501759150429410982923698597211534377928371089251844974983916914530616606276079003183905415935519078062587,33672706805350636962137944210448438341853393635929332976635656490169538035316768093592799859819312409131727559165,196739780002075849433127916062397176319]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 53730885252383979267630154434080616240213270029591864859242996342891931588430293068778954597429016315348170961423529712603991142812517500346333894722180341393781750080372334265328966185269176735704591356522467892387969552983681427204616246421495900530167213099436272685977558876316782508297449337181600189095934703572817675315086143327479991884556025586354784136249501593221413419984112495023658632304903934602758015788891514718819278354125081443795192397000935347559725160996029270024157204589033876919664110418805921334102041352865059268002675546885652244762422372092420118347448706100413485269877361862501448238692374437008997006703185068869514381522878050575608370825875327737300835895058514286075426615206187997470210795687317611517362053740999080657205109671526266891479283649550456124160123778120465301071726716640761276401213344363821608566993188438746777072266847082641884377779469527770643531177643626410554254564631098825208739147313963138412304371750161284012648866929529532640190146387158971325614632315593370768748229552088750806095875404697899776698452423733985288585580564528947643903019438898352890828564718196096500317866322125502659131507149556286785212565352540220652024352270084994674392171460478162573552640297872973008187592808770620016216689787717889058318164701629779000766012993768726462393688409533295287028304446616309771977334671639799688672839875767581302612290843688728173134226845355761105965055104557071515178211466912147202833363991172396412628684426368285418303131607668538986891597388164729838234703103832886894961094044746682521984377941152970369718423930842511073786682829280246530708030394411354198480445544617591418252517859598532464072022049043031217844495365570143646716217827172719965957756362442814606641133836316071783917357739869194603470012068205754284949825271342311920218500325530509349555180805135929040487548952196932297833530177889786171570024473326015301910076526551461303367370595435234208434411261734811061107102930636428315472842144980701485230751600154156848799174091238294814045624916293999980522082100399714544393126736222189769417981461707451272399657163762818530456476868999856497932738603265785562712903131865865612277813494601984988863314015805157162953371381780468670602467053810139635758777078046837989781732428627877969164091457875410124515818581934403017031242076454280481276331450216708044218481706196745643498035970414947463056642872421056187265066988722745962972479644312843586888362470086447955813624751344231803246301566943310346397086685426600908637165662594942231506792360838751950841213899096596835806177638107356724595774820170807357963665551424406062352364208724530061533536144103368935708166366232394355969415167024115354114223223052637840018973116048800431728357111514208502186955848389242827110045123269119034203187982357548037077214317136312607869436833281300824260016878641608643830487160444089573447140457523272403540837144480028976674988884410535458646195436171654057800309160690037894704167250540424683558304440359550204081014861212018270407939048044509286162002823998709417294162154480088790369091726436479163222447218418693654608721376228091561758565913031720128272973054379940330934528466329993598919831630711242333517359787185801478323953021655641710026165586557307770581685218851199191459576029471510558800079101866736107413972923548307046650)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24015403025095670316473141196266080,30506011840789780536695022758959713,24014927624687332720740317417151075,24015571418791378817263514471897701,110356576607101798486824804139141376371162039458408,30506011840789780482614431218178695,3169272790188170816862733474447,40242687687381390667784777257949840,212690516020814649356425727430185982609,25962603507745050016945417319389842,30505942512520360158487805540702867,3169243775968373949579543354007,119857585710319015125355296985217002404918193134233,265862475835275876673440246468148992670,244591987919657471765212120125478967967,212690516010925636151978058582066207395,244591987919657471765194030958567922362,16414960158396883624308122157462081696673569468,354244615838900884223001227105633671869,25962762000337853134059480454011682,28559851265248772599962280142052132,351586728002387962581041538487933836070,1034939117892725422451871585380194023366611974548105837448343175749494774330832542941415840553,30506011848043777960030401059363626,133425568555,30505942510102213371373159853071149,30505942506474107620828778805762863,2941499083746621057438617541428,30506001937267399876005604162313045,24097929125166621222000362884209515,1236420307810151949886342827189641973421385660323293044996469482637335568688926325673308029073856686824328,30506011848043777960023795399170953,2814859607507362968965365026380577339710350,36348613616830967290882857672154005,200727545178482882498184913062997466006,5449914949593412515681875845095056915375764297740289374121006727445138812224260853008145610607284536356215704,186104251986504738041974677508349729689,69145754588289803814379571264097858696755946381413499984568942725432525638460838891574405295117475305241507371932,69145754592773394393844150319490665762912161421959235833102819561863354429342233011550332746931334350467353385885,4536115777825355249546074102686,54455112777958980426655,27422946905149826026989546490665888,37159692092101738334143883918810017,21905774882800077508576728058010530,23853123972658047252902510973787043,21905457970150020451226353882209188,4912437462133696564074226686886,2931588309728765365812755438503,25963197755239945819331059543710632,44867007691916920606535989697026985,24016086405474351366305971874012074,3169281252668745956693143198635,23853846944154740722340325673245612,25963197755239945819309065552829357,4437082994599965161911707769774,5137999137818762790102804203333973091427431459213403141292695741414745292606950985258281342687632661166529455,5137999137818762790102804203333973091427431459213403141292695741414745292606950935734635142174348519328029616,5137999137818762790102804203333973091427431459213403141292691356017743599601207155533575502545570878478982065,5110298694438806177156432042930,3644649025913053013605127527347,5546266388730122256313482353589,5348166961139943741889718918071,32453905642403350847595833979313081,3248480405686318590380841638842,524162340385764779103574476117583759368862121010234161839784302122088901525096198480277374599087620463547,29856905399158139304706844298484668,305742966998171982208312261200453180350,29856974740725743986867969558223807,2931508511032147689380639906752,3723877189607998975727633210305,3723877189607836898917606005698,29856905399157844589160423312759747,24015403025097441167866622859058116,24015571384942783979584009139952581,2253109508427356937685720945313011380555872908206112384105481098526529412528947185083243142086,5137999137818762790102804203333973091427431459213403141292694645288517299746998923325707214480500382704442311,17850422154415481065726518270893000,30506011848043777959997407119580105,41657524977319446616675792362226858838780171885514,1377018814961397311337922372282001047773227418799971275,11280538132163766671033091220603794473461703446645128141772,1377018815095212671564847581162046185396555404418620365,44495928687205315431928423229780534619696357637978425033942818493316474143887734822625176110676909159493985737678,14274088619335996136739946431877354068587584463,110356576607101797108096330946540970069349691235280,110356576607101798487359603907814437536325272083409,1256558050324790410200453223934945402805265999554298437808538077735885770222206162326032421349522413820883,265865153459982487943161019915586509781,1101598103331327228727746741793955790030711895700282326,48552154674371923909591,43829788191502278695896,55635704398676391730137,26773830569670458128924066040617946,43812263020971992040116267060927451,44461359499843887198057044671306716,45110337235605698947248891143232477,3169280052007283877461758483422,14274088619337862673033919497624092194050939871,168090530201500326967235255770181145508164921727968,44045386015502121765528090257007226051672339010508439306316159999649642333560577718935682101161589233329171341944710389406689,42090488937011304776522172033711907564973518513876198533469760523803510957041794545216740791451879017826276711396,2901984522646476960621228546986305709513701,37159692092102476203906832300874726,212690516010896621932307325074059074535,25962752096817538832985289760185321,889048991724709349664006518457084469592475979370535928,350926495242691863256592653627729189882,3169280043742926342063968492540,24989711405600417246976269611572223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 101455545996607165251497513504279327557415026555513140848257583925861106985686729677076809323678844723601280706636663534398398784855571846722330532176235080176097213933103633994577006470005452449519202910028983268467731838514063337717088124692901948587339279506949519268388028335321575028651796373151163818859109489473683262649884548695870144651496206875402312732053197179501570875542888651303934080305622858681879903170117200871510806659717934413054219935674415571675840039150611558958338600250270417183517219245305328682444478594994218877202612230150658525564203844574219335645777312120795714236582993213138765135372469587030018733218372281866056764468158166281142720065253181929639995143413208264796212302204926032935696762432126752721887672977930359935225697300101996035675015855594084302931310230823783088463164035305487038729788805326185503964152691120075105978199366568814070296875325998791096209993341211433932556788946999523009872947044380570854810296397110476843319417919187828437999043349328577979066162334110887363868798723380928578270590814394922003598710034102468648246574849683922703475205245834892679524434574761956006513489407703876521230341496750395779332568562879760343554393453561757685180883999983831328215068565951305543658031806826382905816703587665541315722084166504452276562360440265418048099752175763389061386859524639253515659216520474357635320828471033198109358599346203958872534624033873772730185268809357527503862238232855584212898729027394004249338229684909690383674715530231514540116936041190105573012220915675321783946647914721322773439895297173573554135703485374443939723273318784162073864040836689457219091811281708099059732937222976210344511128865598208081753295181037916034525192893251084688058853807982551443028604225715363406877460743318455652207005336962052356524661891876260826379670893378703492893279310792149732330441377622969367254500964313536723961129042026170125833510050086052265824138741629187506435791113093278295854140383396761535414908022410796965506337000380069093089989318112030079853984752558102036539831654582318035540461964022997520371372570859354123190768502237846726743319054568701613033199467200877043848701513667095006169591789468400632104307367350554463975270385562563187966221583102079200876364218905693364239048143441353790828427725166274257991922946228359131957749597182254993379827373178176891242713483087135956875160840439112804304364484125459141261150529602113144298703839816082811992982396289801734686968522567843912740150226554681186109594626760417463256564290875034169545826032449195118112973266285950805035501978017954243738190689899803709875027173634341866444168856761454805948740762582287449245455334834654584669526387975451514665878225113676627064533536900164657395702671847140906877234467646226366046616547005221575536343136371142940425228319321367151764964292598328949196321503817558658870709008861282637342999392447033614403570310063260989535313638558986920950354631680364479964459539143995091138798697910496533858816005433871224699385016725712894655978315692902824427290336937104831811815418752625407310252650772345556165385765297361016562757422044278629201476269338481540255341102256877296464812925344664552609258974827640935628950216193372909652941187125097029719146290253277455823305700638940057139639666391578591185977328303574488146006526510)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [388070205934956382462778370,30506011840789337598651277476895748,69453655358316969541393652000351471327022510273323507085325549186531605552055882616554654293297306629,344805285371996608729269633300167946772263063665673818386184302703980944417624453628539065462486141492916612973566982,2901971893439123215611988925883110001843210,102823140363,124841914806462582668932860774001279563690464436614773301916017841926129406834480940948492,244591987919674398055284646012853328909,5137999137818762790102804203333973091427431459213403141292691356776077829367849250493307905294058878308293648,25962752089563983933311912147688465,212690515951490011878973037893922069524,69453588510942877268459186525880639727278953566653051476625870801283910810607875434103482920497945621,69453588510942877511248355604282006814892707468047528409141138104501234589396943616929788744431672342,10385623761770341198625959405952024,244591987919657471765518364900140162099,244591987919657472651088220817162935362,8478221253777206430982466294355893613187785051199749170078535765758539165062915109536256284007491,213347016440765175607948479930088660036,212690516020814649356227553649929002062,212690516020814654078954333288272796751,343615092466507613579640590598143024208,69453588510942877511218691116984891227138196082120966060487319949476829262195390493210779978926496862,15386816557235698162646047766595127813604699722234711215809327051193099376276951938327826124610655,13045727517036719166927110706241671148081301497456006077537,344805285371996608729269633300167946772263063665673818386184302703981309882236767148391108949837193654264973517495394,69453588510942877268459211856835791035133727359944282756953059311782421210779170344875291982847646819,69453588567981377486174921678265797923049402721401220971130771358504808965518083202178404297572719716,69453588510942877997048985621526817466410565895030389625578296548619016037194006120630976960220208229,69453655358316969541393657428105654326219170753213429367571229808562136753957321966128904664225258598,69453588510942877997004485272796197706004406777108117034115184904081360925998517863544409151619832935,69453655358316969541393615813887980985659002413644570650478093216105556417451546071727125126478666856,8478221260740521350192304423560539719822119912996601828540903017480233961331919249910685287685225,8478229413857659052234515918897115838802972519874738000259382736446671147788713273382843776605290,69453588567981377486174890919556463615997968448220067408557902225975767363445348941832344864295066731,69453588567981377486174916250511614923852742241511298688885090736474277763616643852604153926644767852,69453588510942877268414722363613510308236302308409715320010215127172304834016723721844444278716210285,69145754588289803814379577232340946031487976446797876853948433725901786488955724337376842839857484009117990362222,8478221253777206430982466294355887029562617722116590274659843444015356631597249581434010054270063,69145754588289803814379577232340990495650243576216919505206677062058402144629835943353433991569743047759772097648,8478221258750742737330101422671280861758130672868116623641749112838065100656846535789250483428465,69453588510942876782717856532336489632339981023301376069584755304924508792765736841121673026973310066,69453588519092514054087961011876623843839691045358327510584626074371078209055664142222521208582282355,9101171472046152706334875215644275195603206113539307387231041437845038379962654928808860799736771819761409140,7339764534965310481201229614770930587937373323313225250119592661997347030796133603921851591980864378431970421,895967350459689665600462820321562978692435831271516643139390989150799424349447859552488789757574074440822,8440643870641012066172187882466626355208137463246376131559753311934232072194295244637676046617781355182922872,566463966424241078328162698194128196289218281159353522341503552096446619255367909570410775690754518711159816456346745,8440643871188158495342303505752715440417943560595466618824118621933369670029404720171147967133094296967814266,69145754592773394393844150319551411219262771396608003556069979645957520475731397663343317934785686527335978867835,895967350459632627100123717465940725797884784004872699286971832331948678430921594943044371067648516136060,895967350459632627100123717465940725797884784004872699286971832331948678430921594943044371067648516136061,9101175952356189843936488241794274127266065785300796957046097227378610100322837365650317513348612329538952318,74556796699002082970295297766558109916281376718204851198205207476717776451106940195848502702175711028434807397503,568963797382029457185363060870035757498820131461181178234054976156494228339645111988762419094393834282112,69145754592773394393844153303490874142144891458320535088253263584851040915491813912103770445454927641178013801601,4640544229083613867457790336774466772384633655451460632068408799125846854045460538400871794378887252707302396735929818242,4640544229083613867457790336774466772384670708920016573250942935770260907559482485579134000842102672206565368993683709059,76360514105272758267000447322452508273482232314267810775272533029651348170062345673254706685770129286342669081732,69145754588289530408038979355850480986340409814728785901743018190634361969699127704209026696006222640814128995461,69145754588289803814379577232280237628605922413331643669360198760069211275235344977337723702053143250205327596678,9101175952356189843931017503942577845637081139253361311845543658845746186009570402803873890408645694366784647,4640544229083613874177571375989075157038053622713572871774683583187518761854534283943849896169169932830740754845006929032,69145754588291170846082566615097257913258751068664925054835397254836863924308028076404057341634956145863950441609,1238660052585704551533164548795897634086443152646906026510851885880179188025440242490788405404833985698954,360819802238993381503206115385403195815299801174085134797341982717131276312519259715015330387410435313517818394560066634901462155,561516770812700604422663592947865210880901963983961271640200457255933165809702843054942827866458871589366143710764172,229279611949351991402619348216074061202340407338161783864790505375444356247068715734113426,39593719901079664444592429204675732,30506001937268728167679700815879323,4437010450491282843585693621405,74556796699002082770026141296207507484283156869773327603805966880289749368696689835862123536398067121535638936734,5137999137818762790102804203333989375131732664563888220594669737997398287637771865019606235641790371297598623,30506011848043777960030401059265705,4516285765540217175348414258347,212690516010925636151815924593944468692,23853292332503390064619897254681823,24015403004543193477223899436588257,343610791872621557239770770623390915861,22392938997731771167368489814072639,5137999137818762790102804203333973091427431459213403141292695741414728959053338780212035838576238883869138266,15387285077003681827622637212123645944229156709862391805651121484692852888430756908141573730049406,80723170469904872762444584423315666351829158698444666390799246466868698411580031824039895054776070781814471499143,116933333969616434252208668891460359412122296524168,23728934877907250036687133182407866278515842442,69297290628843039061897146681129592713300146627766730064820397081835920359801357252047424705853072469498198597012,23853123972658047252902511779093923,348271771580987055188166378730661354916,171570691269643656533874705703098992302477271895601266749901235603086535455698105394456777169264204762960701007240939369747201872604206046647,329668097554835392978500526735466339768,2341268975356205881830385299460412090523065,40242687687381390649757184340434363,74556833401701907201503267245062702061370209372956848147494429761429269331395751377766751761398123350533999795645,36997412993724048735553802916240832,48253064674209843166504169119687127924807309522211629874205695022969976114465684005454540610014599851841916345794,30506011848043777960028193713593795,233962301564954213651421284744609406404,102820715973,244588336937369965121498335066463706566,904041075565377921906117698310321995563766126219632072,25962752021863252519119547878776268,15386816557235698162646047766595127814609134088591027079348703556860366907185943367487200444915167,29856905399157844463046434238012897,5003676841290455337918644995627851461247266798486081331595011391332926833213780491272063914162970469429848198672147389951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 264571043680039101140312500182910332100722903571800028996080360831665729315037862831602514326603319847211720853235408569252348087935578447993203879828252579427741793614981755770880858174697469108822633776997013942694543971315847666748585545850270139611113785995553649804587428355183878536513348402059137740968512071481673031070259587184069066600575897054729307446555549474190130071094578868632419992146486942850928287954485336647380271673561853356007333913708919323599999347278564959556297548328557198579241381258483916631076145011518454817531221330929455174224261910192584541938355063679661046646879847133696736494588590282692943747784756104695829887246666649252294281158637784412590823112618531922340112138017281289851663584394645684245575571700653110122439871971509072043893473677126006440564506559236791242352481498991749119754908320538163110500851608532691768259915631689069696936992613294809068089256617256630807069750033208072045790420154230596343670996340404731943215339528275083619681656166244479072748665921855175160459382187202673881367562164322961266593641383155272698704453720030265723409533150686082282226990048156575503592425384582132825391972245378979107753877178802001193969551600968813252627488898420800218763600838155315424200036085783520915920117464226915483960165545979408451359652976091753346990350225962521734060961873378539085363583754543479243423592838236447339752912740836294117519845293245603315942737306928676846166036663912155665831478641193584460409677183194776720455431411148919105718182618680911744691415356650284414310181837959914665821131320593799071953810746651526629150004017712080779118420192375011199053517305160297732823908313879807243480690274866660879466966180873622362964318967741478929403979628030112220197027891596032224607291884773271643644815562415879168309087932356960037200921104426753314025165277931554503537701672835576917223900235875753828127499276786356162428181053651017200371876390275600119825347889752546542727916030165874015482780949547756429362163641784297810903653981674776133219265950804377281616708826889012942340856404345587553809718322432293851474372810628240037881532375055817918699789029236232701331313347628580513725140726772196045594850254465591116539752750540616158806183984936675658752871797181647072442139903859389488979036414498763450463428213666077540487563842848985346787334742431285999850274940946521742116184754186329073673195829565367998909720694047560017398661230220255432686452106184176060125260799089155964354594192325700753176588790005703985794110767750533514836530519997337951025411177386409756740175578204867910449113268388222398015584868316575756649015737044486825961975301873362515778527602138783570544340889095081949649492814359653972776090353940214860022915630068229157888870937328261864584868983753533689706302679113077643522382367360491983296061667984350964301235988045378599303402251677669181294701818755894573271005209455643298876046297124949722620882411041783467198617693011273541402106738648126067175903437072321354875962722916378623865550472352732333240146679686279107757753303115804913606203774414667712149419793180556670926824863622032823623870951044775678942519403909060272701612695101749746789648350659383013667265991666)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [94768700994,116933333969617100732574493059120497116948065427011,42090488937011304776522172033711907564973518513876198533469763513670351722271894741302280137107475993273754033733,56670241290871262356432563779897212365330659571928125854163732460251629519908262486034304092676493538915990478411,156867321842132405853503949265734344269,4660951428153585313262494619776610815852141552562990946296523524291939086766316003106782669884687981341679182,4660951428153585313268462862863945547882206936939860325787523993552789581651761805544327409893391857824669263,4660951428153585313268462862908409710149336355982511584030860150168445255763367782135479122152430499606404688,568963797548903444366987754946413076778303107101596205426382990355888188671150940007771172518828661907025,60127351070439651651496754563747841197029146412726489746834410414368790095507031330698276783856374564539095686738,568964344695332614482611041035498286584400456192083469791692989493486023780626473479691687831770446798419,4660955911744164777841550073329133322677156747066562447333444049286776357325087772019422338095910075813174868,4660955911744164777844534012792056204797218459598094630617382942807216117741336532471933007337023917848108629,563979396199995419810574581554810698443558961449632450817767841870658233949016800727800203639586845913884597399166550,563979396199995419810574581554810698480612430005573633351904486284711747970963978990006666855006345176856855153057367,4660951427880178972670586372398900400315574867848908120371988726128270325055128637728183558632023553963302488,563979396200002139591613796163195351863526223561872157092551903542566043022762343705901993922266969352242706476277338,4660951429520617016257845619175827318656828803988061212751052928630224933955500832758829187365528603784748635,4660955911744164777841550012583676972067182098298839480173359955120729968160435979034234483743733207187693148,30506001937269170889530869017255517,24989711411647997950219589423767137,38483182629838483195227502305046907053216381231858099142733377524762595857313149002665641999673501420874285293161,4660951428153585313268462801985084949784600698705973120994173829386133535719979032253638615543473183760948842,3308021213146746176318850145899,20446451664062114851138051168804461,30506011848043777617684252483952240,304684726525559599541821044,30506011848043777960028189687062133,35421351767334236495479,5137999137818762790102804203333973091427431459213403141292694645288517294429762332494657100623273098569948795,38483182627596004222757488048179090471673500709141766341467959020574245699811344119860794009405777609463420788349,27098557114181036642074975015214719,289791500822561956476607513468725763712,42090488937011304776522172033711907564973518513876198533469754534203533675968613595753223516753138378150904962691,47371563053654512606852,30506011848043778176200983613021829,348932653486757012514218377358037032586,41864844518202969294263429038775958,16415090826825213277970147000060749493430132377,388071239078751689385287326,5137999137818762790102804203333973091427431459213403141292695741816267603848995486622656769830524387204374177,5890266683863506245911153456993057608008704775660599349878623784607477005094086551296327898747898842797153980,35780706147935804951503742209400510,719026694807556934180471816005928351108473289362068905317126207884657230038466370609902257900517433908932,116927892587787329545843521772612853030165166890701,17201523623840541539299230637104846,2052652361666616801837239256099342342266577,7716754817406511865505304920685925201629781716,563979396199995418443542878565428245747798538057060280007579662765180591695956566814584559632603320781721063244537559,492558749978240775212160535832429822566750309899133553031769698776936186841711982567818645589246841636090522217062107,27259733045951483361420256730561248084742016711635604430947283161098364167645120536288,223311733305124348873892234532214994871767935796386407268049376566889079807384416128442081,37848016598388060385576065076445692204633409345084226150681968058795745093026319606191728805974656511617850638552928195026658,4293937892440185070416483808272046294889300661773693473302961091168577821207923703908975873516864118504660708,4519429845402068272673070711610366909489800845270674421400444344722041500102384648089594363497451600542050795328513351400,233962301495593302938909703538142617321,353584464723875827563219733036420636395,233962301564946960096539601562290134764,253903155390880393044806541060623802096,197405935978098177416615471339745058546,344805285371996608729269633300167946772263063665673818386184302730927015614308114648373712303158253491986298768039667,23728684425434115670648450858329950713468231414,3723878398533908756916214210295,28640664045419411847888678006300409,74556796703484306618181277261371120232847441629683646231157918993997748219322531584529760870299481564826610802428,167497332031996843532411393868174728962,4446984094996231338632289558276,44461359549411616743750903688961797,25963197755236404044468907309571847,3169281252668854067275066941192,9101175952356189843933504302375815407413133491811916032005494490473826014018194581788958556366537129285754633,9101171472046152681887956701197204598605805500068214734453469882225723544320345357571200536618839910641671946,29856974723800044444341828588969740,81851808363671560590140411176162909290930966699789,34888131550802225155689387042217742,25962752089563983933305315077922575,3723878398533656487157964775184,2896598495838287357994034758253653700910865,5890266683863506245911153456993057608008704775660599349878624880733639662410361797259000890942645592387591954,2003779316210487748726800763223324309593875,568964071288992016605391786126950648966173869562948464899647887128338487673021404605221483449013598527252,153388433877537891870172512687371264990877197162163246475439899156076209841163259296566469753435168533,11240517578030162189033256883366650669918101270,2562385146778979052109177481598833345740419121670218460072799977184700577486266102332031141338957913653910994138475634455,4549891071638355204385110300131858758770990872,110356576607101798487468609123372257463435822112537,110356576607101797107680383093341082296983585300250,4152116482333012315984299498422194794631201527742987324600361727139611,1592405421380752873125748561815830251067470930804252444,1022704966094541477223897995460618482185752284664748222880655143881281419794287103447918550814,2060145019929749903983484870431,44045386015502121765528090257007226051672339010508439968910784050162805462846221477833173389990411336586658765496743461232416,122075109073016077989670630593529067740166782917845796274543237772949555533034797152748917953226637512724786026498759392078227479629056286497,28559851264043388645262002928754467,1125543340671128423985212530465956086749541596939689765,87787544360,40242806535669791162333527121764137,254545553090875405858667801949280751288987968568451988927283639781518366714018088118725363624296781128555453641026680414193950509,234622859526584358937813670010551050035,696978715322154366013312344543984573587252,8377999082247637404124477197886538671160320119089133840210295484567186567805869219802514095972151,74706699708062976606170195980774739590445047356126074806739821581562803671852875970480496587612394979417137454909,44542469366282470133262180394639166,160190797667983880637699320147354459968,37484279964356260222626800415055687,421300193136877425720691710127393878513581866827867177400093024074,107070094093786744646081890695130835763606978691061906827190095,32535282878502091715278802390818641,30506011840787714159041205748670290,45284896247278657572083645460046337352500053576575645179348911108606978508533942162808877966855856186892738017219925160075094,49041648098452085675801974595398687929286755001270696919632136474676834646001475525508890014406018380439925853707098610716068635071554410979079972042832725193891678,48253596819643448596710487456303201370941721624642530296074372654421828305934482221544193906783124296205401694050,226112709280880689287114112823873172467068502291809584605349892838901567636706230552209258206900456605545603367325214934319603557,2559086912301887650048164632692562303065958,4660955911744164777835083960422251680919120838034162407732516379368594891887442161391003407962598279334698860,1644411893807714120905638920900926028062574,13045727517036986792203046685924415822942896730077643480943,1644360053834124851057981014944966731308912,2024925172660147315846425804035812497481726003581283376260771416912588959017803592399509888882,253903155390880393044806541062502850419,343614686788598934088823120400445677428,27098557110554701887063462624305013,26449440761774346104072076018163575,20892646864586795759316194190902671780450075600534528195665787,2073814034817217003762910727165162503020580846258057656078867615918508438181826165338726834045,309093609839948774015241616681582410263306642236743505946860987394089070470014687587706397899820802773158496806477695,42090488937011304776522172033711907564973518513876198533469763513670351722271894741302274091445360252000145612673,1592496034749919884308940558649428019412092296559894406,24015393153007870083274670648598408,627197160378266942151221216227291637137137629298511125646081023121915156134440769068851904971010469896073,38182514099435811424479529596310436237728143517558525953307630620455531335461487601081448745622594381993029509003,14318020388172696730525442357800960131483148176,21905626349338176376777806958403473,561516770812700604422663592947865210880901963983961271639196022889576849946109020039636184975805614753362123425947538,4660951429520617016254363627812613042913825587143091526617963624420222321216087972291539466772550833976483731,433460250674449904229666596848418792781924682034329789553217281804714189947724714930541953740298992105780598844530580,340174603066268696484018608537832042826643364902836038234738454205270805553056,64283676790314378261675503791539162734437694617294740241588135,233962301564954213651403263748223279016,26444770846461752818433345180634697116738569695615390039182870033452934709981759035659928651505914013792659523625732108558252,16414960158396883545060615944640194498276401070,4912451969686253803995791794095,35339273541604490807566324430217932508003237424806448085807211201796612020,30506011840789780032247877854732213,10073941880575194896657542805344811088386319607222368480221637412300595645599457931164255367840554916199374778,3169243775968500065764688535484,233962301564954213651403263748224851901,110166583414156854694910509325092001449316722864344777174891294937070004975568261557509633633415974953007107309329630647296508085712348880832,233962301555014424677034017337763700673,3723877189607836898926196858819,24015403004543045903271312713064388,196734181383506071096749467152341540805,707651731196545830311873435272664323013896943514337525484024668106,196739780002063761798353350045605306316,24015571418791378817272311907098573,26611719848063515574542745813032911,25962742157029449979536206826610641,25962752060549764190503218990456787,290370052970161854091564477485846026588871671232438229,30506001937267399875972618813480918,1022704966094541477223897995460618482185752284664748222880655792799541655106868234610964275159,3248480404210452950499029426137,501757509991363319106186466811044083480005270909645354007176961781656447590789488152358742791303496572891,28502225811452361162832354720013255841776448675805,25962742157029449853411226125377502,568964071288992016605816767190966847008485942806785652813201641643347076083467538790719045768505267953632,244591987919674398055284643812219461601,69453621983519533276817853332850516422032859765668558842172537879054337054246199935938257169456144362,24015571433296865213048790492389355,304677791756888929427988460,69453621983526495984630756131959635581215751933282450015892116168331076319300149707867716264506007534,11240517566731724224850591631307758994962259952,20991069220407744657393431508059637532190146193228091505408733975926658776486461568297330884400865475534641274197355851259897,92082319955669604386140088341340552932010857635839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1668558183256122038435237879516250659791854055085313318006483966125866648779283811643474346821833893799292434026448591567341190951912589542422924239103421272029500045528943363585953113746364931816221661492760653936775663160241237633819503948668754886902963055169986852399437012800932048720341699483933812331111148335148049244832670796594938344019139454256951599490075976480380511045994341857780615342974507009979704357707063479104060916276199457309281590414140108663929253238494368116941755717626884718794122118106902889268048748354431537695019429223022623195229144079684116621012540780034718344295220635419778788211342550475405940193031726822592600459028031562221383620259235836731074816779919413276913352186131441642933866306199382306043314117319659615241145819632069865093810034821519121686330599924959273301656211046034111540247702876581193111785523522108255094700399026857517644200009532068639727967092876091092352400974451345622436404311416413373139844516895522064239392799773840513508271711953924187808059980561479054519487254893408203130838749800954798205317039101370694704699856076603884410218728104298552594160542705471373330616677145194543971417666449319245955966968676842831827804390675455178368181541407719365761795650197160558223345914957495473932102305639899464220993663716599421418785208632207398287519603557197286003459437612174334640321750573151670901922961286819106233412348959092143749975518284153559928984165349241167151563965508277176596314750718211839393128533505418041246274679942730963857671364185844148596884652519618564455205854300575779981901035029652870936874153588030341566633384877275016497896652684249984559783902244476299398995832649486772823741005826876441993510952233758918354833667010773159607780778361437777297042283284459124596344913908572626640203361965607818638746189491437557977576716994130815906590004665118854413039042859903598104143165872854363203629009692257338116676879114505161082863174910716402349748571450526941340780265020885979800037885828899763444885785959130491894963412959235768621718354169231869435383306747986027791529294291608327096819484050617180224516123801313092111787245957410018458903112316200225729890491991830790145492473373348920202580943527246799588850042640613331770954196310754579835306032373760887394388623002683114167377299680541285810771955684383607484244064224606098226481360954384994728141233515185341957574649753160744937742553052121749231880119509270122602308226242680728541758926324106079814269066771755786039961237026095764268575859457541091810296258979969835193722863144259455333088333547671236001680215458875653826695194545312740858776409973082704290793143557325908910205982328055353624295509909597919800953499662583026416590311602651696806600508360217299900899991389028805026607088963097983761694567702833679839991138203298654360447595291117872806026726023593411586359825028933146528553256790332519279369836980433810328920368587781054901793146628661193802852536703998858988043224821870554856067324113129230081626557821705942731766016572762186529042962676611888649859275977704045035605819833753661594714233958218889882979617465401797403710050834513886489226414351774479441212691820778681700943978057466791694817781656890602709490684174512703073095282955274287984894725462914712480671352807533857580909541256896468561538039601764353423214939926547568044651698657863786962592917226554755559843589533677787453606114055006237765544547167408252701155365906978148654988646487806436803783853973706266034352100119611001337863647871231194721290372733877594344266959550614711260422615577205083449036926238976)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453621983519533276817853332850516422032859765668558841548106110501951477184785088053032272114327628,25963197756447100751516811624718416,14274088619337862504664399796668290998189957204,1484751216127785373920747068845963134423286490103029847,4660953671999422600027390926060701423193585875025210525560285997520096851179309595640269545184631159659798640,2085237168689145340499443001988301682121189631589746328844659952321254661397556770803184665658691522413396869867042576806060908191865,69453621983519533277017953823738842154870533209476445189729095619687099265954533182604498421650923806,148872563039990108965068207619275676995273348304770430909436892828195942724919571471877799971911380876078498988900318673951946215239691903265,26611551472500956498200073198608675,24015403000916268444427422236156196,12163081962518817783149455310866174412600562093109428101459,312791306084541217958540738893152234879284914310763503584155213935926181341758676997664264638205668144020589054632300,4660953671999422600023412340169423130056531543249326868895384194778102761252351768989315064009838745643753922,315254232103636856796127650481188546113579014974116802877545687813225139487977224180525446718331935675022618698818004,171958839053597484866119189499200956125144664383755694001680665546636854360091931262524937194635496357853102795436429418776601082,5492263877568434729694052470080850774199531507906049222310748953584391898251970722270616218197515532608931415361009031996742451426575893459811777940293865808383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17842107940640947015804837817118065143440334251063594253110419028072080064916648466854013493414913478308305000787141647805346850791940830685620475097635670203634829464050390226721773449433888331858033477735404420183252102041295245477431240672573417460299810921941887318834830971554294541448648436456137072107999807847054465009752565856414473694551306231216584661704411917873178412848677748196181418977528601797068848751397551783914421231095796769489526260162754174127006986890640993949329427490771994711883022799328346472001424226086574081441654418932680423390361460889304391389782610470088534854438793639087764341322179657387096581563497501415841442334337973817952673691400398913175812352656178675726824862230280121199705079365672296195278797165086284747588219553832746000828863567531644160929822795827431640243192504271264250094301852519752705208484426501167410093635903351068922423262054231054371623423671570637121993173916756552831586579010333968159582385983379281520913679506998364311633542321906127260913736825461094725245226323773206082061722367325804086281849901742249018735605091670564099474033472074933556295848779103343357150929472288155693775094945896524379239727148973098059354281765947402755272781993534088002597962384172980932796014948545234284180197135693986897844963824462710970131525653213146718913181118017426329424820963550310964729768263534660603724820764453355211877391550311062331803233455987749311941274352439166724107098084661188735280384394239974996588970648815622332703676574567150684675799059676317951864642039397961534348283053426616987816260999400094513988492473598649147344173749132323344738370996739040121289062998875053560226303457116132069450677292000914716680451630279839537125857603373859324805677411477368812909993379623872030520851989537271856922282797724021136636232636938385548793702231867681185626389928152446423195200354658913779677961635859676910652188478773401465280557558586538045589877486357016105851161746261504141168820309143793261638486362783808649326806424133958887587743265763360069026080380676157909722424267150802643791143889763539680653983564708967594571478800221917042862404265478778370483766294715686505556098262549450436099459249484191585913729258565856517205409707493168321904737398402906259946418104764757481199503190258233091335146564801395036084377540121273112471974834397996008412477040110067113834532237712464638577225934134063326227982774367857769575326303936859348511337217107186543532059345419056635138068540440016111877249747987835681904599544457812278096920363940470668543550577338843833288253607884929258316812419823967901441740229672837013225825020824889962190726067248201789381403595296859113586084721641498966839795617912032122648551133830439145985517605376438306589585903338697397045320548887170533902175043638532358672704970045685213305049192882701)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233962301564917945434038917296322028076,69453621983519533276906793418071018607266717303534252478113534964777274666351583410571518529618682635,244591987919674398055284683396248675085,69453621983519533277025364517450030391378646186883357531695298721721006796000150498227615932430263056,1644403251310267126261055404498829869261587,568964071288992016605391786126950648966188681514469510836959636544021349932538245364455787501204405330939,37021696638633365846075003557143146397240398080306959127622019934831684703249930323501173402333347218450453249078575885296639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4357496281381878974877451081466033854060528131206527113879171572411213956321380586757580703807368675767081792701191020832976608061557239265352540972656216480819361732130801963949440896018896831044817489888246223570708110920620876814268576539213138012282494350756419950217173675310147297592906110436269290139859517643757914119587132189464747276574551589762330674479200579532946423557796655682792748860579628522476085533721979493223451859863864303148519960731669016646741509957118879823842740164464365391078769992062890712826727308024450063644388681172036645062779219816477698572895377971818656390602209751710163783534755397538757299547220309763629257081741616799677862748380531305494919525967914126918803626566189888202862284466046774854446679931637616649032037015611995450441390714070973846315434047460832718681581981468453249442465049297416904479400323420176412019223051501556260043564038315366483899676347948416798124697196367429090272947356759818640752418160155514698966940681938089324775978811705894180168137759006386479713498858950705180572622494317667142475558615054679747894652076279092263441073472384233547623829632559589913731097978874139251288577536780060107984408812214856954035105342247997332762729214108452689043640580242610983929820919080241113604009326051933343944855970972202097425711264701313947652989450498246292656213495697488395411623865655358325421844578009363258192135908880219334385393564196002580703318282999973444995426849118580158830615273513958929259743562494531791740728875253857121726257338171129741000523060718932762433706970280866148411120412361799828804040514331098400643917605201710127886244157968314977872123245941943824935847357025381599571624781898369185011374320382330494126052821538507954712496782434741831823485231984931596379665166196882346690446290395131162641636982628595001195691561716495667416815013076481923104311442871416042202215854746890343172314223137396268165468516030499114469635806492208178427188218028451595848383811700978335017322125471511727706586792247354175030964013272813609447625222269801367748106659935995841945703728966333296337719973099940881861490183593332087575519426786752151860931262696955446070301813049916734203866261082491278590348059199088959367853949046162634475112883061909504296209043738507551402589876063717250969476630793580578081396975578289888581715666792401191693846011954553442590875648450341222657915726325205669371018172551551532296133277701228798442142441547194689154197216295271027902839560048483123354047172820818064471645654789051465695612255649461690452638152437060997016517524728228599112873846433658778125012214210507861318081353711194175024365325304992109066484329065593227275061009277848373802840760005394896392656134474215846081441247550472469235412312260740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [265862394982954168886102676221156926476,29856964820279139865489271227327504,285800814840509416167604680891240260625,19808440474223976912809575462991401299074772046656164168820502844041543304562287074548660718056889568782379402627147108724439180397093907,29856964820278106415418404123223060,3027312792270768627988418544846853544944661,253903155380969617552058105838779999254,1034939616672985751581458051992215460867179330671855193995656164146964681815884789936015123479,199440217764764792873296401808130332313175993290285285815573551818170414240892240565216281,941986671073048572063879070445656477574172,117845609599820413301192676913254363280865766898681015932366177726110305461551554575508281009899676703,26611551472499923282298785941791777,12677928587228905846368948685008243599342445728517588067407,29856905399157844463046439606854764,30506001937267399659755852475966574,204715715834672573900997509266607875183,25962682735907564281258820534019184,30506011840787566422932642013619314,233962301555014422905876326294680806515,1113214386825439468677708590894923662909407427115624794228518780340563776099312796513345865565442861540469,9101171472046152681887956701152756719601225078615544915879900572347109736300332986684366873082552381643793739,70273907754914997984710537405506635367321139429788187926343773379263405743930226247134536133173683532,1210125705284224374573828691959918276359285813439427306245799123719395259914525771734538364393,568963797081644032676727716932512085905974846370410237738680771262638249298895043176271563625775587501548,84329412589242574119027094253794770060396929075993412140983875387180821427718666752241791556043935424916930799088,42090488937011304776522172033711907564973518513876198533469763516958864210730971026383093698541860374495941993969,875483959606678701881038528457922768588162967468163322073196570101,29856974733472189105285956805895671,627197160378266942151221216227291637137137629298511125646080487795134716748144709206723968615563978188282,4660951425692827915687753457111139007741745941466401010855234524320388286875452769512572766318228862142621180,3367464108536527704703445378559]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2288654526934725228924680038806163690229221071872452132083531289636667635769371610663597951516555362516437907732447335582510342456704210322714866302605641663232410721664167836028507371513316387247505598420190961091231539695360332021777105725339726291049867556490894835840699533479498460773928462971351465100288547622456748306453283129632655128764622056023220979933609289895797357605409156187932163228877546600067473230249421347705218843171407783499263641809120328258636367570302045725140075293617929178157059695319872791175149700188105921934762000324362653451383771267047226581347495354749467792182529773814692395945368600778852659841567861707444566105466799267173012773052514614070079252443003400510627237538314275711980572872664710812930806487169391533473979878201531196833380449275624166000123480161653706533155755566658799897905900583460950579263625980686046462804098482800130664215197417631682895920142338884918014002109250553916470607897894689947263317930920703829602153454552244663626933086366017343343369635807070273170071759326868724486410573341505505126652276697574696172984811832432842086865416773301664049034681690171991861650615747939191667727118784990404317380570949096022817049392451792410897749333448813818355629030814028121996741953281919355494434351294895975364108812497540240865602691418033625666534459829362735160478053619519981292892396156728543132590364462823614291036355188782383083552220427335051616596451868214230310675935106300500932990304873819699014288119592655617426761896916498394180563316487962743991745506667295812787124036292780649007141649935335936575081033426487143654189660647271437487081649926374126049613029448888124602355131317354813357186692560393587795649012385069331682844064196182281498329516010053239410379592837576890758857296327960647557307682369831635540280450482304213894622112135689108433235157687607741177651595720913063090586509345383785255930140849826083950391497334332873186800880524714899752591608353907741132861792626248602997235568337851114638498594421137671065014320099981489633543677616198424694971192762673866445064651086919423311128917761778981715566051710590735817425323707687248439070150321140060055208368069275088787941778692686189411332937645931138880942491946836542919598031700988103541811248440125170820749478601754934967557723310617235809728129354985636747745907855523771438929142775033204653697447816325942506539607323765903968974411994881087975508372145734299825513668939429310631538685383485289756556453080460341706843879455930214048934256740260175325469784638417313136686956097464339331800623240764348739195509928758461682448681086444081100793519030249174050004984029348255588933424919355193556984659747395810091232009663530497523364861169739681416973513819241030258994217843471594342073986680404624344326422666788238412423828837431234392382306765936592041009573665632534567743025233082671595428261453369354045475867155049745241)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [18172920292967542598274927687899862914462078650484671741874612564604315731312047681694622430056012832508894085492649637371104459390821888,4660951425692827915687753457111139007741745941466400790160910131178565377927003169943728110049234548080879105,4660951425692827915687753457111139007741745941466400667555272877425279977587600787772470543028434809460467202,4660951425692827915687753457111139007741745941466400790160910131178565377927003169946147290016171100297340419,568963797081644032676727716932512085905974846370410252705189224997383468741801346190338534001399272941060,568963797081644032676727716932512085905974846370410237738680771164636927625664765698819550580236582233606,4660951425692827915687753457111139007741745941466401010840268015866653543649689557989976080656117824594486791,69453588510942875082608363883363291736569195113575473589305103061594734281021300310491403711955445256,568963797081644032676727716932512085905974846370410279643587404280597356159161079626675005343746385618441,568963797081644032676727716932512085905974846370410279643587404280586057072120180399015513070289555662346,3046560694210987402954360281368858272692247683755484727001390251773667402106846365219597460287566361555978183159387891211,3046560694210987402954360281368858272692247683755484727001390251773667402106846332552490235877473869072015869711250204172,3046560694210987402954360281368858272692247683755484727001390251773667402106846365225579797624412215483495298662330902029,45397291991278341456567649265659723769012804087333153590580675777400544317168687687933033185339646848228644726286,568963797081644032676727716932512085905974846370410237738680771262639579013688470458182473515537472267791,568963797081644032676727716932512085905974846370410252705189224997389450916859103336654645712166871737872,4660951425692827915687753457111139007741745941466400790160910131178559933409132434928312696055515639789495825,48102813046633797335092250375702733459661720347583857352875480007110819448730421222205782115148844597983530034706,4660951425692827915687753457111139007741745941466400790160910131178614383904751768224549507574869516041168403,568963797081644032676727716932512085905974846370410252705189224997382804127803440433922918431768589739540,4660951425692827915687753457111139007741745941466400667555272877380673042672668786656062436398897937845954069,4660951425692827915687753457111139007741745941466400667555272877291475506396417048912375605868107798499403286,4660951425692827915687753457111139007741745941466400667555272877425279977587600787761589915503997966729979415,4660951425692827915687753457111139007741745941466400667555272877380678487190539521671477850392616845868901912,4660951425692827915687753457111139007741745941466400790160910131178559932744518437024974132079175267724142105,568963797081644032676727716932512085905974846370410279643587404280578745993595088261717441784862489028122,19898762944579702656258680673454117470132694266029023863414128777613813380568331721153475710334266873898795222220545491450285261253092891,42090544034732784271695180047922030669579973022378558483864815119988899622212149371678269772471859101446480963100,3712378257994409121698152885469407326141453626005096206653509388985384351714961971406863024746550745982504102407757211165,4660951425692827915687753457111139007741745941466400667555272877425274533069730032939133872944194660589479455,568963797081644032676727716932512085905974846370410237738680771262646224504570855716409392834616613774880,371894615992552173212202182784284457115752891083433194214036626228289573713797337598933693300665919643722359674873377,45397291991278341456567649265659723769012804087333153590580675775573577953175432089237876465960348829536267380258,6752628889271852174214933443486276465790993302957790038563105130559397880109086190422356626752665361198458403,4660951425692827915687753457111139007741745941466400790160910131178565377927003169932847482524797705350391332,55317535860915013011168734769039576807759927606213330552143549482563963322479655257445344363467901400334590912037,3228125138763973163164268257916983644172695290219736546355095933545984165416700806817189891453804491520485408818205926951,254548858128633431031014881245578492768904747373456892255640358689392499031208057438441803514759288805018278958472674326207374888,4660951425692827915687753457111139007741745941466400765640981477324343644193450735538781172149408593143244329,568963797081644032676727716932512085905974846370410249712033871743694292422953703324638864150311731308074,568963797081644032676727716932512085905974846370410243725723165236315939541790266933350297335401040422443,4660951425692827915687753457111139007741745941466400790160910131178565377262389172051270173597331017940706860,568963797081644032676727716932512085905974846370410279643587404280578745993575281221088875700464103040557,4660951425692827915687753457111139007741745941466400790160910131178549044373390964886601240543640981281547823,4660951425692827915687753457111139007741745941466400790160910131178549043708776966994143304091737451141375536,30505942512520064722319259318625842,29856964829951874786080820175349299,5137999137818762790102804203333973091427431459213403141292694645288517294429762332494657543345130866793883188,8478221253777206579222576651149257325490385026916191651080554897767351294446987877523219571385911,4660951425692827915687753457111139007741745941466400790160910131178657938054119083203449536603408139156563512,5871925420731664713756378219690275080525112347117170087020932618055519952236788891024260783399388827839735353,2085296738012743045305209591704999439525017336230335921708696097629819829479598402101676424347298702289846638541072418045134630921794,627197160378266942151221216227291637137137629298511125646081023121909838897849938018738047743727140709956,31073342830132589419263744230642906420305629607034184823598853456664171405327338070204317155409429917407659998072416074049151,44045416305794837099736430645228458948493933770768201216814326902608934768107722875405751464789767075810311507725939787277972,1406950368939949107073995426726954530306998999320307360,8478221260740521350192304423560539719822119912996601828540903017480233961331919249910685287687841,208410738986829975665800564248829711458490042601473345022572869952441272536570046215723037134889871897609258543140855784085075578141330744995,1034939117892725394407039342572740718466120249752871365881567857103047444469899385844497753860,25962752060549764136460023461881605,4660951425692827915687753457111139007741745941466400790160910131178657946029892706105017807434729445864351495,312791155337426094369292913218801260555635775508420675879973801307957883302444265057559330175017182945197251046254344,5871925420731664713756378219690275080525112347117170087005966109601741640905007837316517109620199533385459468,212690516020800142246590349681066223374,568963797081644032676727716932512085905974846370410249712033871743694292422953703325967191857605598357265,656327848222774820025808075744337721891610827606442588820094565490053782570070559062962567264701233786487360146482967,28502225811452361162832354720013255848373518444312,30505942512518736718875538816247578,3169263123504034410500541163291,29856905399158139610951618959681308,30505942508891959097928450569905949,25962603507745050016921226989840158,171958756179494517777039719541672640820483896869921852096275734357084635849737230138587884616103954449297951479068496074926827296,6752628889271852174214933443486276465790993302957790038563105130559381544560901824953005115406641134617863969,1604408734238964923575778960157139717014373053010913123,9321351819491236721267872167942970631965418092638534230704663650903805307775331221215820439757152442835380096,69453588510942877511248333891829644173169040661349578650311070008689744990493274939207479929367275393,1034939118499831701446059428082702729811049708559651404562627683135319859395617152625360873346,55467842586212538337753661527234094377511860820960348467413544493836362229264959065647499267271501633915577280389,14986318988000527522196981196688336792116692624292838821466034821209373239354737810074153898846125,4660951425692827915687753457111139007741745941466400790160910131178657946029405928274530167218449522073118640,233962301555043439782220548170882263025,67492380614500616268669347773767083887032244670999538971474910683867437831512839060257698296597954071559743318015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6822369108871426760089506446098441281414788832068542731459636397305096425984215512723873144112516456552028761349526902486419678565420908282227941081151433256956346178813002283521775810002184081699807168415845177554391326773990528505381843359241893144156781004501870548196455609595877404429949925831913582376503468857471201018983439864311524175932091013549494116821169353025331373643448276256777584598171665877475463786466113650752159320976820414459291053368839970043097763031530737944426390401258175912647555943197185569309501455164404084912123311513104835153883390694630824144095381102750746255545651285072597547796643319588968825181093099347066471652924097793194941248406114788295460797594431893306693867011091347315209943773015948603343697057843611869417145375270199569668861612927121486481311594077791796440249907677488042601106636287103046543562204058154168752512594951132676714269651706918257550538428807479444917428064080116590423721973293642238520406608263781049882814070618689243803870907829570824128032520496937717793793234184323519214309139636683563573090999644289775126846543906822956073001272441669527907597153997774898784947174836445184448789287121763791482142924302653597948662972387710577645934458052434559140839862633885403977761250299903661502436493469770422946031701189764459674847066892528357627547880924052542494502447175706580056539982279019216878296466173860525150595878917367310249681030807514495764890991068089664966606300135456143147715823928838285670762189517617954701081175754818072298926257493433562681802398307760865844944442782420848653980369980145706364535856626386763481948886407271608320342494105876179431685894544689619496738749639700351400734697249735466302395729884002965098470507413071680363206179242393365338492199099328175282054202054726765482006337807378591097748942593005729952591573265496445562516630941995885603253964915498474779691073484288655898412537360248734772330602777844175840523759185055510373669771029175906600400646313169831175522234884890783307182832619668588599926096196662957877826969962024545505084193556350565242205194108499240178585778589313551356194952553956047741516015327500325088645438208748911012533441466637321136798993479604873943633684759164664532365756846546473610492590446941725211282501784697254760510019657799930403252911376902746550084088579761868754965627405078471650742855021433480213849724189710873160477558694010387689068372697977532762992233380715625080001076463503808076235052625725859794059230985846407125417931432265196293497836779209439682491347300423313273791704837943358959221027347872684828140206762290344796701545943656377576533969832906738353000447283109237249626703146535133955263829588005511620319005943709696350538879298078800737503574706971481727764736829949171813259437228525489807481106709543548309552055751459497032522259840465239081941195655057548758759124823205641574632481492563959338172300924294095345206849215506303408112795269316638965714983759089865253509053472319599111508489509499944811415922296511279525346433600526007837583694081558199124844561464773734725278332353495928501226081387571131445001914544089238595605588095826838313398816644291295317710373326170784902)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1829384642089908144799436181236369237318932205113871926439185820323127175042580130414291167442,312791155337426094369292913218801260563049183207155316774550134357728382518667167545665287444434822249281877102930132,24345729707612889755041063870325969724778406453057395149069564546490007739837307791573,895967350459632627100184411035674671211548956775460958651552222216664718283333151784150572410008162642134,109371014460411336132868996621284543297414675381599900626061490580362962999055190951714019962741958871,109371014460404373425308070979729092504624607079178837053136219330251258452205905328651021369382906072,1747805223165612392653747998189517231204569,29857420399139886651762124353087706,7339764534965310481204710877425799094432460990822730209394265644278082552031464326846424380292052795317659867,7339764534965310481204710877425799094432460994114542793058807223725791898192335918113157213056103918432528604,60127351070435823462029006925013988034282440699100130063402392850741046022500102132654648158924244875894811896029,895967350459632627099759474459342112785323890198081030256638423674198066987875050804025335014970896787678,68845141137692839316825532612517868282799903171506019298934520563655344235242170747073721547035649905075660368095,60127351070435823462024929869121900603390050875429822426155249311216809365912525208972078037367736127282191902945,28559851265248772635984466669250786,3723877189607710745351482026211,28559851264039846546127481236924644,568963797081644032676727716932512085905974846370410237738680771262646224666869752671508860362947509201126,28559851264043388645290591843035367,7339764534965777789489349922332500146121721974209776237133147493492293275998127702666926061172017889999431912,84326733843337401042202208529129243438944929237582706956509503301215080434724374623706819935446839861079133235433,394058244478024067769075715077756792501549718044401433881237296575437520192468360206933071881400846008124492484815082,627197160378266942151221216227291637137137629298511125646080889317445958792695597228351624791431854532844,3479275611749555806009808925782865945187952878,5538208122126034696676346320060081354554583187268939263265494878536007312413070793837431878314531294568154282925802760431,5376637732640971325651419756497614617736075899751977687599405139478629732434980125460162322631264497199799485475808454897,270789515875589768333223872867425836044348187060490467880200354971314285138069217566872706109426685331268874136401583703867894002,2332246036804215900374415359562191453559487294068923375087175944218867,31072858658280448123903183745798155855579192787198029344190174670568768062546157137907826354771984307259843996635485618415860,254552824464446172522608592737426689395143717801554677942956066605201611517926827359291376149754450001113623120016062317766748405,5467049107285401552826802383096,1113216574610218057128342926196750503548538739180714822655910696841170705127235229689421949639022331668729,22124517204281469781004442167215627727972870394,4660951425692827915687753457111139007741745941466400912775519908903501351276872462533277604575414269696387323,42723304368214339901832600029162916868837124404839638778245029312060123185635099871528604051845439112573754031722690848598268,7339764534965310481204710877425799094432460990822529342138733270493639806769921681521109104917829946213247230,1921983935365441814892974800071802889545985,627197160378266942151221216227291637137137629298511125646080487778801163135939666587554594207905175677188,4660951425692827915687753457111139007741745941466400790160910131178657940048528984349725592604884062584285445,38182514079275646285314076320654450751420382752492754268612795415156272260392157219390369563133628467844198017286,37159741609703309695206128017844488,612000591251831030913129065800856262802959200307125150582148594078211603886676586491091282570830647163753747217230099,20991059103942202519364933939456428480729583428233529237919839851639776757608143540547343767583834194272074340525315998198064,719027515827606466318851066918287648212380776905527469891010251584859567080137941750524755572816502434283,48253119771931322661677177133897251029413764030713989824478140996420524460957336963059734454785219524884107995633,48253119771935150450777737774610697111075825375650625954193013365661357309373259466164980290670000295370320620027,26527695396304038183520210435908582723060201191932826653776945143019377808806996985674802159254735168872366008989160896047615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 102088592877304636719080320035773981400427122858018492555099856229999588272318887471630988061903238710618112901228589159585210234178128981856392248318588230110480626029024042068574625071898253206804354760809669692391410568039277503580900448469652789032122597667930189140910807113594220596240306820706263768446585526054856040777009603955935690668382553150694728534156952215767768213119808342871047060420255229618228385863342751898772060455479667501299259945767433436922474146436492325027312627611918141230708124218327861032886595094602130954572791501195444033950726262422833474932476448400862778660950083102874535003098472958916358957618692137423908382831994938045748525481760703072485056417170628522027332675099680843734230555869760829306620944261427347784793676166685563395688221286830489925430746273851328047759670226679654889257706979299645253278139046977140328128979708196114870214798906081340999581802314321712622631160662186022683077103973110303704972444771127262624871112966057432870983136831139818660901294398919618916301833056114168607489454825514663868368532406882415098017173355385347034028698373130511543176616865797518242622296121367528200761316310285181063850108469478522422932141094580763876928771609510079466849527815282036981237793475810095734888669094074133595987917700859331302609925908760098505153158434006788874053669682733535386347615760708501859022428030540755516120218782985747738017694906010505792841861410050756179151022527802913317217127034535836083219263058706478954333342040539977408022122857801808867551623735094380260638838554083389972649762943815062739698479718871665581275752545950019906191404906449504524233593325307312256797163186248523852523784904601027646581169921759896441131600812939461118139977854655858326904370484220893747876193657933377059917447930628357817649325526630401798438151046213946676931142472989188207312228860833040467988207021996745297532662208139151297575744426877789542056809615589584778717696791016294350773241463809583751151038966523722502220564576174587926822296803988440241594966931403566031535031294977352957645190865686193691797547170534791415231644858334226348744769316464069658124434788943026907462995103191822292527756146786999313195883577303756191440063937493748027335085281615635725326673360808983493435528284731179228281107131850310142827346026706839456722141705095415055442967390914922895586857227473819636047094375821404730102370748063108046923068717826321752465018416942759651455637204896459278258075463786801000634961936910864550920745871290082137373876637199222590788103691289306744756066714996486858976437443412201946830705263225743327440265001633807771307798117518618894547495905018676645093660181356806663392834472508792519188921379395099444292631442359713670855122303504186007719640573540536242466800606071325238779206750114612764693979438711044929199571975864807663901490658888151149795159418356422774151212355553684082796042660359503536631725847793247334164449427980115501793531410875349358785952505275808895948613202003988484189)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [371894615992552173212202182784284457115752891083433194214036626228289573713797337598933584357106759251786457445149189,371894615992552173212202182784284457115752891083433194214036748845900180567661802614049640134423367120802690367597137,1307903432148279706714714085003568428089756296335392246276333865288405562303165933631341439622,30506011840787271275027462660729480,1236408551270715905605194195203553737274456996274386384220598864312522869714869494678040495960758058855049,4697654129344748099821586207520463369425744941322441578765041561894753183727615395021522968938217301442931338,4697654129344748099821585782509768339069193022140389659836388551149992187941888148497881340917359830724881035,4660951425692827997184113907633107586118173995436438715742517876636155861150603935035831100420882764004436620,4697654129892361788393442590370134281134209572030946086738940697420935059461185773934343462500620079988845197,4697654129892361788393442590318259425155891916481186285455048514702670106330978801244666464865074997910153870,568964344695389652982585849030474326994369436175535312848467184723883419103856316125990337651610189146767,568963797081644042624588931093379692130757790973171773486227711294034040916061253576785885447362839685776,9101171472046152681887956701204631575579542734165304717163792755065374689430539959374043870718097463722486431,10981343295648821117724409447194402172608681415690032134265318719079644286643295273879050859424604,4660951425692827915687753457111139007741745941466400790160910131178565377262389172040388513019179658807192413,568963797081644032676727716932512085905974846370410237738680771219086094747188832210436376465758717324166,10981343295649671057624882733839801474597691924811558097768454910334390074251718307650065490095069,89959164277955142596250136556506534520722404514808749078438766390646154435096243093207510596622330864,10981343295648821117706315497620426577236621644874114877739107225420395832111001002910345425169395,1122000834337423026585020987064294636359802035802063508578122777460917842653618670180245879103974381509354497179815997794502707410907074027170815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3811100379531889595576293501983312183183207454261640971886591618820215670640237234248215810208555759757328712890360255913220029686316404723880361933862663313496557991734895577802470144083167687851536011337898446935806420539876203774450949346922247092901557080103458757320429561231787361633179607173096596195244361625063990118451429003352800236717531269082782584787008605759327731735726832244736480558814800907805631974929793625799401152421679561009949528384824272402991899670905559864285337420177454556389188270372484548117258506040272426887326433551641444723604014381681416147421905135582158173363410201780433471521640556416938322027440392524129162575531137168914143248009482235887782307500704778685012125772589533493699442595103968043253591151320530148265210486305726592365377436844734994546615232056484102483500182117375016119354935397045580345737838151445026178440527510985801584694742547856664348470866594583504206975890703981406570806635389702827883075728627750976996669105608249663425434322357333234502726014433626075513519526975418433248360959988943827398488367880941958850010760514816962760885965713715065971475759604294545138926961176000742316162179775698134647735125734275241301102950710061563370950112010417708232636335336530433732635231246422299347928694796082822320301076083405860290840822318454935710806731665382653568980622203241104984433868482540715735748034385147350365305107212417761413973683670861545098376133884281833191480561714278140771869690704114234077525875088932011317002985046457204764411416286480479564685509503183699885131027454418747326751379779555518808797012201195160656657776173944285280676848879463112518490821867094104910345698703334013432560057623055129833551868953950729653892896169234291259027252665753858651510697096359786463043968599619408451158894473601900598210141838898001043103447480085382932757906782162030422051033780600954524272922927665891192733336466759878423305993276480655080276647680943906298261068819294798833683828356134103069668935520970083273595085855563231123330975706352235131199125585271897638395661213740303918910525348214913265424530188292349938942792932876632126754201159461005856277949935958475381936829271061247500234982749997773903292321179325015648883150145672757543316361820497324442458551717470589388056020795528481381185132194380766035073314267108951474300847134694952875297584458527873165191301963359822319174197618677980562509181586886399089515717672014201949563173506819679387429608695687743422485144801516258930081713330591292877523294625147578034966529396366738693396783473329173564179428748810737975675089022295305438671537580236735684290703173893222617652830553961089032890473875643629548172861846114613931964696393975162162599130856520778652168784017944148034006437930530967230310810134806635453464849550545098578793493648934204504751194976036222409932840768721317896920493062368346714164349021660455308955576054038730712092451802832133719181495369)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4536115777825301100790985239592,4660951425692827915687753457111139007741745941466400667555272877826758732686922778121725554714807046028504106,38182514079275646285314076320654450752325339746967201754239927343049125640597557806007553486203451739111078079533,568963797081644032676727716932512085905974846370410279645414370644578648300226168152947346256308310486066,826535263452120696571993074294822088087766346234255814050041202305690282455860514169786254949347632458815,8478221253777206549572564800818979034842239678129044246402609449321764365093380272496963812961344,38182514079275646285314076320654450752325339746967201754239927343049125640602874961419236982619985390811484368157,4660951425692827915687753457111139007852214324580957245390616130743301471129383601008389600500535540022619422,69453588584278660125559975473259471811274708148950077032293353709980273338902642098127244748879146271,69453588584285622650869712486249647162748763640711483418404516578024439834579146331085420216136609056,38182514079275646285314076320654450751420382752492755272998175799000383076205360118070951976673735808654617193761,38182514079275646285314076320654450751420382752492755272998175799000383076205359955811675147460372417076606905634,8478221253777206786749139335334875507831989612096333752543477571251251560351726290955402525912355,8478221253777206786707525117661534947663650043237616659406885114670915054575831889175864779320612,8578357880237797275055339547274318961429544981009448247917799719425255968523706001604949508730149,38182514079275646285314076320654450751420382752492755272998175796077201379246418420220449576230288323557399309606,9321347339181299708061551873923422065904770900334941122230190150963274412784141209059578439600589850844179751,568963797081644032676727716932512085905974846370410237738680771219086758712129805473121458895009242787112,568963797081644032676727716932512085905974846370410237738680771219082106414144558268304201362043662609705,78314464831436387978662528772800764979822500656740484169899291305355119008540996994619538457051001610915153030443,80569065710899267877436430145718528526103155903692471245778290638026039672651021100344689495500379565825810607404,9853439018090428857912763293934698009747949168313306117814420334777330859448626211780286685086091762043301165,38182514079275646285314076320654450751420382752492754871288190652505575029058542306947351708430883436252509613359,573444107586028820779002222584141661103388174446993485080108887940262616955372228758217889008364267089200,38182514079275646285314076320654450751420382752492754871288190652505575029058542306947351708430883436252509613361,38182514079275646285314076320654450751420382752492757281842385593111861052218114338764924342503583409498635742514,69453588510942875082608363883363291736569195113575468473960055080454520922694311886966494077678366003,69453588510942875082608363883363291736569195113575468473960055080454520922694311886966494077678366004,4660951425692827915687753457111139007741745941466400790160910131669307014817167394896625527874056270628629813,38182514079275646285314076320654450751420382752492755272998175797904256848207182929418188352136523543912667786550,4660951425692827915687753457111139007852214324580957245390616130743301469800155625035351387606844701914803511,69453588510942875082608363883363291736569195113575468473960055080454358683229360333613218721840606520,38182514079275646285314076320654450751420382752492755272998175799000338474714962894565392076023827120353594944825,655096535529137492550424355741208233960202085754240543611922391897617576935755352250956571635907573277888939959627066,1034939118864082118738383628880101837340459503555102686884903843370034686221661706101337468219,568963797081644055556510980496109542876523253644621832137321162089797321406582634600688294741794376232252,568963797081644032676727716932512085919459756418573882493971695647375667132197894815520650804950280023357,74556796699002082770026141295843383046973235844018546763127811636347446538302697017369151915027473120089715354942,568963797081644032676727716932512085905974846370410237738680771219088088589162697706585722060126965312831,79967838809709166571096723112940458247094981171171941358877245103958984006355790936192758972673834443142477229376,568963797081644052572510772116876812840161954389471388114333475603647740506029196902164701451083715816769,568963797081644032676727716932512085905974846370410237738680771219083436047808347134870523764271141203266,568963797081644032676727716932512085905974846370410237738680771219084100175008597227506875376845077982532,69453588510942875082608363883363291736569195113575468473960055080453709586683994566915429353706859845,3268472793109081109877641994979530704709089529824994429077499850094224885832897080678549115316739189834601623559845555526,573444107586028820779002170709285682785732624687192201187926169675309486748399539081220253463282188397895,69453588567981377486056328867870054142149024113192635424506300406085068220335921237857299769109622088,568963797081644032676727716932512085905974846370410237738680771219078118486728663314538030361291060784458,69453588510942875082608363883363291736569195113575468473960055080454520922694311149060702332277337419,4660951425692827915687753457111139007852214324580957245390616130743301469135541627142893451154941171774631244,69453588510942875082608363883363291736569195113575468473960055080454358663417482673603102499668077901,10055266896298089159941075892551992418098823167310831687175996403652517687191192096732115552495283635725905230,453161253772615786587494275227972213209168421993105129438486300230049033126977380582447319840866194685156143633902927,312791155337426094643133146555202193922881277260114208972394706388757630207363005257636010852614278061521280153267536,360143129065030090955714078570285978161278516560146711337239787719328157011587660946889355802910367054895275506445260141914860881,568963797081644032676727716932512085919459756418573882493971695647375667700105363717767422675473316031826,312791155337426094369292913218801260555635775508420647905391941467071688512451846299283321931483972173120285446352211,568963797081644046106458610691585664778901689712398947270757723468571467512211553671088920316155862822229,5376637732640971325651419756497614617736075899751977687591177214785873136534326034078388949450421590605460335995463511382,2562385144524194565073247545088419926471768272964981907197758368586872413848541018117122873422485992284061934885141589335,4660951425692827915687753457111139007741745941466400667555272877826769624381769306545102956256583716578635096,171958756179494517777039719541672640824559460853023293276521042854841292863492956555785665250935225387389420625716350597613071705,38182514079275646285314076320654450752325339746967201754362532980302477496254092790409332551689600058212581748058,312791155337426094369292913218801260555635775508420647905592857825325670994881284479108139129603998661122003373763931,9780047062378746569541217025285031227642459088659921121854817491916949327413794697930508867379870512141413724,463011755321714406390564035253008116660438356810721491102661060295305310848901619381689174639917896880076996240059742,4660951425692827915687753457111139007852214324580957245420548415963348218374360419016278965622448631345950047,2562385144524194565073247545088419926471768272964981907197758971409372250400999673762992576448842274539747672154597076320,38182514079275646285314076320654450751420382752492755272998175799000383092540907815658590840545117763336658857313,568963797081644032676727716932512085919459756418573882497625539058025905563167474775721562541164456947042,38182514079275646285314076320654450751420382752492755272998175798635007666872634226260753939281301662162623769955,69453588510942875082608363883363291736569195113575468473960055080454926570886384920374973022704086372,4660951425692827915687753457111139007852214324580957245390616130743301469134892570223698937691258637560950117,568963797081644032676727716932512085905974846370410252705189224997389450267782365013287437467070259899750,69453588510942875082608363883363291736569195113575468473960055080454358663417481935697310754267049319,80118145535006691897681649871134975816847024854302073830577949888922580776688397195316583189662845969811082685801,4660951425692827915687753457111139007852214324580957245390616130743301467140969446907910374079899668458876267,568963797081644032676727716932512085905974846370410237738680771219078118486728657269613658277775805623660,38182514079275646285314076320654450751420382752492754268612801405485974444176577592953169696135284082420322774381,3793132669693919606843718778154651662634964551639915139599469416096700611001872219575818837460975603323298388217461583214,656327848222774820025808075744337721891610827606442588818286760190262418019474901859275785238493367413936673366584687,31073342830132589419263744230642906420305629614447592522333504224267774843496927167827796904759942415789237146166249545379184,568963797081644032676727716932512085905974846370410279643587404280592039247177939963183390115505264242033,4660951425692827915687753457111139007852214324580957245390616130743301467141050576546324685613690278111194482,100895417901870202218112647692094641347488251669274811260567619422695919322149561482735683531935165811,38182514079275647086362180213178891173562644070224076460076769079750873126102676021254167665441944049567213399412,4660951425692827915687753457111139007741745941466400790160910131178657940047961076880823345833013539011407222,453161253772615786587494275227972213209168421993105129438486398309763648409999951969709075126306876774785581536357751,109644420801002249915602656600565126808900929392847661006895133616887467581597756600912494868228582911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 502214885161444050650653309255397416437919714627234693693309857278819074752712047218000594859712815773982657898618752293944040459192698411811024514347100368794423173704181682079429803112837461892140453056232016771950142018303818077905880233372090264502244606569201166539947107814918207000869190100543258008298687778261906543704619580946339973592410073539618652289138534231907230349303624681094496396909061817860998006352203353144517377897253759315715446478177536815981406668500628307684535588930141517345610352141743877858054310922878838557387835076647642871786469020149347664315853233052901331420809279274733034674343532087022708348914616457970921518979064382304321283114384024007249160126597520138087223547160283948385998687810254061881803856768910363774399451210834753253730809158042920526725859673127709824341017727577754845510360974287815795047149747800153716896267215385465620894089182243536075732544480983199205755367995911720516798768617414381280181841734011703233181079305369480363980892831954654316825193353266687228104102479422445315049187196405038764509102601421321936809963848796061932892009849152281067983554582615204327777086681856396920588784916245225666721215853218105950395292316471465096242484857341599999146011084645936956668102058670053341224930667305814255549496545506486044341818098132146172805676541492583242627500218442880621317926584365318190280006060567150888879025848776315039951037775125279829786920881834975411889392682812372354469970319354965284590960358797367218479407505159407197342510477712081699970125828788376759671302061723743443322123960169100891096918938604964063872464388238959157497262724564259754770617095559286834712947214526805315279739879943409963213704678716909539610607331055664299918461358432995132589290309162464353001706513639328697109430418428086097071553113421980374434766550018925897116959523386442239495488043487653098590195684188899133612474137872072290933945685845414512178597497057199092169277459904451952770793490710170450439189287883103351143518171864087541492208781682826169685691339061062239043214244843295378765138692350266293810603924416052209876777316148630170551908384993723148565991217280546094569115045330644851099763016958260351027037241179591113518041807175588805763838075482020689331665488069502741642359749671997274760769558932224081953062201185196531085181946337330907662834038302926236037778002897098059610784233043176304158256682964600024773531655112896781283426692180465445676958450263023962668864303306438330017092854383797248067943897385714183309550731980152900989236077614877063142200614990014537179559506155780725934782227924535936822041614873141466765557998540377526379991179987802950726125610550547387426236808702633317585266702973778373781065039994018725662744259768841361538321362334881887199558082232933254419593807180715130006850312333370606166016290337924417500849451762789583722419661420483331820235928573305543548973623901615433742775812820890015794357876039628864823424156627214663244561515126871961680454755174331827562290259986445233294119899116012772883753285522384723590646048706687484239619149113322454082115976164703869382473892947804534785769714072634743245595928026460625023382736964374051415962901169814052623323902874055886242128)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [40242836246231324289216501672095328,4660951425692827915687753457111139007741745941466400790160910131178565377262389172040389546072894175747092158,9048524186843715864454692254182913133136835136427309477571,69453588510942875082608363883363291736569195113575468473960055080454602052332726346074237277007097542,30506001937266366642092126008815308,69453588510942875082608363883363291736569195113575468473960055080454358663417481935697310754267049678,69453588510942875082608363883363291736569195113575468473960055085772244202218120707366783272884481745,38182514079275646285314076320654450751420382752492754268612795411867893576397625491083665340743748729213695405778,568963797081644050084012459120883883453025484230613433981358239929348548312941022365010339650598342864625,69453588510942877207498808296959962890757881601144691556581831147969811268773631799575101365316333298,568963797081644050084012459120883883453028776043197098522937687638694709184532289097843103701721457733363,8478221260739914243885265403475029756203836939278804772960259865313039086394790538361111589269236,568963797548952334723057365821935572714008871276641172863207454140072514976316842866691219615693024636661,4660951425692828058288230065118280773247252173265871357059597537658817587085698968006164516383223838679346934,4660951425692828058288230065118280773247252173265871357059597537658817587085698968006164516383223838679346935,4660951425692828058303647206960133464967447047141373295743979516494979566125979983953800274166078277276511992,69453588510942877146805238563014549226585111012885326976191946431929958857216790693373759005669830393,8478221253777206682959623848024236966135534518215231847689009753608492237109167475362518230216442,69453588510942876782562231964401536665691304221216296642783288681318515810672651674337706328050478843,20991059103942202519362697202818130633628918320880461208208426917673047676090316875205513319304657695513690952016142444637948,676028851320972059633082505963589635236213776621631501417564570860110901765359553734639465235018635080064517701480189,69453588510942877146805238563014549226585111012885326976191946431929958857216790693373759005669830398,1952185577370334541832490699749555621044633301720234837357585088333528477099598539846162211923693489831045335995189032739418675457792,568963797081644050084012459120883883453025484029746178448984455486603286770295697049734965427749238451969,38182514106153405112779763085112568913020040674236916440183835601813805903914719067158909732306085572901494435627,204451227295550740930577362329384443657378963663461833798413426217204804469227657618780001996437378454800764453873863556553879346,55317535860915013011168734769039576807759817137830215995908984168672320362548821126092627651862707677999128489819,8478221253777206675547119449811022453636371376610135225595385333104419679165476558417472386084701,5215247115260539538797924808247426375590476701107849952713063262123565934532744699353359367101064972591874355974723710815,312791155337426102025738516814578642020323990174135576229193483798213731448321615480914093261294143798096985791246198,135891429498398393008280197225888819307021911917164022068557312362532087791224093243739455060827025278,38182514079275646285314076320654450752325339746967201754362532980303012774027889732880546725955302516365910454171,233962301564917944548451073385712037822,16588309264941210084000485917523478080119821007031681164015058878550567263938777569188584481730537,53062879883730653617221825381911690156872707382375868969414226932668029444439998209939924358884225985007270866925,135891429498405355715885586125085702352320850296813745101860365360068336748760377333364223549944999934,4697654129345215359223326967076648073034303381103423143297085696780735345373168098353855909969733956579471359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7087747199145942692265729468538963112642976653991405097560484102204079062180982840462095890882123144976307605525969716040027718279768694463570627589416304297664149504873639312185746414048719148008255566163398312609863689183566368173132628176871464493488371732596231368886259139496032968768342082288947838363384713101645472753985171790702112525886961118120895991155369076744350286857667234494359208715330783598458851791786905109655380019946459524727688046063120184985730466553133214547245056934344461262701311800638957725379930855141344808671542318329650515201691015470266164653599186001372996445725609506052499862353204088891978433453553964099886738596793228228233363944567538976707115509448060022118636285658961616074956968741191262101812734676027487425779836178335571346481585428893481585763404040556738029389104126871711826562465236901617035175431511526844054323322596129134556188450863793018528401893366209563298715470714158253400077474317672884936857564628929792340589778726245866788275606468565959411389180666405427705741383648352274720595845022865597215831305326901184485601400617663341668863439784073059468466261564363097383037145793201098992829041767362008481376904395829616703211733922026652707256928328255076802648716545963405851552727088475508305208901995959870060311893460312092984918680081620696894620762888176814579063142207082005139891763370092298032004736325948408909212772766151350137591462820151026656322526834082181605578895464807893593675003336613736003915714637749164984957468086507003908327309655442492432746635370441096936302130226509818973925547970842310782781506558019650144364733958841655427035607729377706680660771367791379702342293731621644629032198804931384876762321084994204283460721379066304365773849900538292819903255241348765238547519039286673463165247453998511669398282534419088455826049067488080898206623385929069198397642209922721930968678911272561223624303666960881592856679043327272270385680900301972784682699597333486271139832148701638748504913575871959189193013687159886395564942946363613645140929362390755523405208361391933602554655405918000388860061537223056102972169138184171445430310806118882904620191522799708422064234120448037214478910643746792432762371301986056227180745152540203718177356769130908112021803603452320573527225984797337845937581526223631501731508516272226443650935903478101148247019078469257910201483100132957922786240529364029835333274852496149810845453981292946607848207623334854269725400354128428719143348080700371583009295488837173444345465552308339474533915500099241934360395590215767711100410033297977455900096385335339716841858372980600577285333499671861805062745860105236269232663984217356179521212946674377424268424680152497505965883157342298992040962166664123844211141027519388324412587677671760589049368253522988669635668738646094426632473413569752273174568014267233463247494204096651718342717759614431617340282077648627095396076169867856408076459482320634227313512979583795044163713181554752927054)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2562385145877010250961146078351885103439078662761954568211417733783954283348547047875221774952025039629486871094581375028,8478221253777206445815614402975690733271537119373326044707735756473540624881629886717823180451895,53062879883730653617221825381911690156872707382375868969414226932668832282161498290433881526274217847870650953794,69453588510942875204121513189176858509998299426988080892201092100107837416190435322008421328878678083,568963797081644055556510728520762676233149674748031827636702441945402564535219980742972488698162070007876,28097441058731442465707358457562955994366597019808906268092568713988043871293187942321610313715588968170481518452190618955846,29857420399141067405472844320518216,4660951425692827993106062822637931156269266980793068040017393643795803437817467912288477323674165866437652554,38182514110635902467477313016208920092192164393781636769527402472368546314475616018199352961319773319566779854923,573444107586085864750929235593146185295908281057458055344712691300128003729647228483894607633605290209357,573444107586085861766989817134426332363614792176533014741975786516041699086863367124937625558405037011024,568963797548923816219388645950594498772857145565218173040240378064717111432240952210251977118739473739858,38483182627596004523142909074580163480977131340924031865487534747429118349532353156960409532816727655504955945043,8478221253777206682959623848024236966135534518215231847689009753608492237109167475362518230216788,655096535529137492550424355741208233960202085754240543611922391891630900764521312210576841900868202961862203334045782,69453588510942877146805238563014549226583303207585535612131961724576075049288953215005753363730116715,2429048211008264484406577230646254573990807405521121077076920016798561203682657680804867640421663436025017655456181256202306847879278,9321347339181199526630741891879648221082646888568601548820524695247587181575542301469388760782162423068078191,20991059126107334475790364355175114010488884995131939092148189175782360527520992845531726541454957656731605057487279837261937,4660951429520783902469232091021058909307405013386143917278278108474827407101490407933163184226349598996803699,8478221253777206631082957182681603410985113133273978609939711221336144197103293803818455822086292,30505942510102213371373151262126229,171958756320715009589485545725125582388440330338133866021247130393478288570115661577903898240754582042550457428912465884766908578,1952185577370334541832490699749555621044633301720234837357585088333528477099598506920722173852030868605859811618951413384924197138595,69453588510942877511040822707230130226859313779916782530059213474523356603826761416461699635281506470,69453588510942876296872765066149460887386080999326611499160216423920163575490293009439862986670977193,238303903487589666502735227483358572461652998597992823745902377956266532170095053112425494831897593901959201850320653876746891450,2824648595312893696030530887291513038808671346682471637801502147579722154010634050487687144871643740435246515613388091613,3551004878991688288789022378375508473496153249186236589058291502363792660726847773808359553143613917803159684969067032834,8478221253777206482869082958916873268814252322153456557754130849316024156191300612845666023092501,4660951425692827915687753457111139007852214324580957245390616130743301461823895164862828711801896346734145814,2562385144524194565073247545088419926471768272964981907197758368586872413848541018117122873422494455060055237657209450776,168827534078626006464205322455644614951,94535326052909117427237283275172774983116342716409367197549592392780104669370180030698886872844564710426500026979883999506465634654607225129,69453588567981377485908094185267443754593505877381029145529850677248754756943358222463187272679403986,20991059121181031444028997280899188202626611840838764369111886210538669625020932486033333272132336840449971710960882340180442,4660951425692827915687753457111139007852214324580957245390616130743345029265299009161563720892851512972259804,4660951429520617016251379202741764414737245360913638658075973668497743751557948120114804607300019968926659038,6917760789623137323051410660430730163625009804943004024655231259765144256786030051597093733243509143695897059,568963797548903444365773371966893685406795626574407032757585131615667416480787721806590574209857163997695]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2994343976699696068000014396992491534348950126326173168159654111487438259660513015288936184897119537808917666110382256354840913598953042474946630922807945379481061515167377169532580257005362431188238178209093565514174937672396902804413014774431993157487850824988049853091341480368846875029558278174511565869330634995256811343556354881928008567387173681733382077080222082302594930579942594569293402367045078501887469505034125349919760995154213437862800527044421244430091157116591789255718093653513175883709277392054381334094773420071740517814399122725536731801515238308069089541799282173275648648903391727352285590949311899921851224547855387900655081074480347491309354819105825244516633620805583595422450645264974387585939504653191138710753120024353537279137377767836717596296223073646236200073135791577915919508735322005994575513346914982290719385612953731456659597243657780182843703066362720685557191593867667770012935044082112069919271810448394667289263544632183305007225631188967736902507743001236901023906378003165379828136668091348738308117235230530088589381770708708246183214475863992358341370372872689231468651259350253575986070968702507789087659079275544469017795031864995122848644424333878259069084634245951092660762630154728037614472626367485563959711060745183537362895640718774697499330832944261017469285612232561993328876646980222784030052298048420004109443897726849792533495407398243905925605039171748062597625187649995285989235669284296359547336704643159017842417780308227094917300555148468304984114475741514042827133425879240005029283516904915263805216510672182984187303584522746414391826406488457938349653904274513718155526611752694828216156039365327102998972817510089488824758256901304075554597583560864503837695353683205544390462120773768844868386596298815064668658499610150285068536208104242083204618444497204599347738861955872306552015614205321143858482530537325403696846711133483478095399600486671939453477185417306644407577455098128282794262998642201814282287166869920258003551592631039455166819569947677660558613606872646626685628681807589893760025626054392852721613057813551555625891802512608100386025901730818318463735633553515377496617450906581985307887598466331610818809640762899589858184544616914346906113720818536324229816255466825121132679432696727213845770294232694101636689492251406071397237252781465999409820353167407131179891289614090119455586363757964637960027619484178188225008482947435897084709239009598968078040976438864730738239752152782599420350801389142454710325021079972584509350027861877091946406209649200683777615364488445283154661071856364202070130841834510866333455464538136160880386395135105933559384555015387569730044641585057188448187977398437337897224241947069792269240950878257874108576561637368311053840067315117415411320359816416676933010841935398268374312248329386914776938145904008548290322395389483764266545162458806799663811261124868349512307675816186669999391081722347703662949818561849634373016360104449556762494539996)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221260739914243885265403475029755199402572922488909366436850006465525221503159581244334912091,371894615992552173212202182784284457115752891083433194214036895968465259046245894191845393101507942144013769572987493,4660951425692827915687753457111139007741745941466400667555272877826677054948840398970870408011725863806677606,45397291991278341456567649265659723769012804087333153590580642850133004603735026562369822309217133697727570489961,19808440474224225050887497226060109915841523750235324446389778313806002640718808614419342888343792162228665048036851128225292180344910444,627197160378266942151221216227291637137137629298511125646080889317445958792695593601574165947545135723117,4660951425692827915687753457111139007852214324580957245390616130743301467140807148004910055056353846204936817,38182514110635082114935957788975774574729279470947292742713044318572115577700261323349069921022642997274377040499,568963797081644032676727716932513632031971071940552951621007391539980120286919115842991343345827959648887,568963797081644054561196463269486797554251676910247599193505348092235284480047877322738350025091200430712,568963797482153849493852015920869797423656163829840223680181174753661045298221542599013853855398171357817,676028851320972059632648519506988210611545636676091338631355339647789197428588485856318696967640057888900616846160506,690804603644619989337253159544542065788450538902515881131835949674381343092899939835599046813221901254203102342525563,563979396199995419810574581554810091189072424865725016485219342962615576605437271382020536516543832523518470736949884,4660951427880178972670586372146925053448931494270011530367488107408125930298257275074325842825979921657082493,563979396200002139591613796163194744609039686977964722760003404634523385679182814360122326799223955961876579814060670,568963797081644052571842809227458174899269615174834573474185409442584494324491603409691585415326606668415,69453588510942877268207211179013996361926575426976919199758358593005916447350210199098663984630444673,35419928594659025400451,17200751131121402225923731735720580,20991059103942202519335813430085973859280154865977013196143774799385143217829928186833721452208886665807854195219739684483718,68845141137692839316825532610514187132965815174659395372874125296470392078394279090565377118419290566300560110216,69453588510942875204121513189176858509998299426988080892201092100107837416190435322008421328878678665,1406950368939949107073995426723320669208317021259281034,8478221253777206445815614402975690733271537119373326044707735756473540624881629886717823180452491,20991059121181031444002113508166962169552644057075783679982116727567681220465337087522701238849828615490069461759709440750221,4660951429247210675646041649369820505820422993770958502592483175473301592245183456112716661291304325908378260,34274098863078281517300953858822121438370237790332559891369691398706621909980855287670071413003573655465602691735,563979396199975259373197340096433410721377038011943767708775042504340000176360674203533077567677252194662468624167580,2562385144524194672590292019907641288128408441458787215203031024064896325338440494125413417744232408243435226550528750326,6752628889271852174214933443486276465790993302957790038563105130559397880107463558023057979364070796524892948,43963934221542437098826092737281941696959520932251076298384155732319898346053565813506817994280234777185629390387741431280475,2003697565037913247745973086131204266439516,4660951429520984171625702077447194123688203314694982274246768582051422821939973509531374447248864471142216541,233962301495593302938909703538142393183,29089025011916815364135221848988376798834292958530297965891292887914298750413616607415378747338745138607529876914031112074188,8478221253777206497690470381293346285843578069413188686551219255708397842252637112644055811077101,1034939117892725402550106247716472934940348926179871675167564561342522830049060291581346690030,4660951425692827997180632098543313115448313739859971182960430887858303564964054801487305535347860599396742127,4660951425692827956435436601921156886540468247281034194274311006861708278177090403151659386213205281136030705,5101309885759000685855142398868773868417466510756627629430136260013810346876914866527976743267112936982819826,5394877708605729839341327473467440996839426829370167613277527828756532603029755797928697641501085641589502963,38182514079275646285314076320654450751420382752492754871263664729866792659247304039880503861949795935103211385844,658554407788785380778970638851005981059500345382100538729070755738439251601710621271056543343137700033526,189558958430644020493370237163045476875637847425210840325078266617635101236042391234826970787728802534934926753392391871040435194,826535263452120696570778809893639301918623757674699253851685283358700794712982579658214322351390710674429,1073225370947643464217310786054416016449227488974595735136544744364385748048501927721459272741940816576716928470575263453429937659156436011299839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9787742758104342477501546696588055772844753394678742806026373828899719125920713939258666996227445340062942733653010913897705670774102250046754227178105571016957065871516666287819895542562444254607820636674567631094333996922918004505093158708174680735064554657604579962870387063909254675429760048379434491055654438741069742139181770317864931499259589154487727172300653641203548049921253914017057501174992426541547519046434123032587691316541437889843488260957884681137456003377184587663175514290945981046858481967991809089695863802184147156058795961440285126202522560612452563083229371451928061890349437860445439036123924879933731046061344760059811018182757701575632894833745824832550124009617353374134870902423144634704761489781265959647055146805253724257796803231700179909011321070200234343218819703069974778117387842469838574703188349184327751417258250993188936528569956996623419231540599758084816849003628394818414077055861390326535641871485340113031957454420991195641720268788833060095711977962108373170077064854842607411834367711389107662243588683448879510228518118623250129220134832966868442738503405226345193949210164777831569279699731355463772825652197282755474211983582308229192954722864863702539586166897699176566750189388522581863192018120581129997324864894539985199468211987295053730907544352839879599184782570093666171339763657937072561377884342578753461203009775652976370379862485557726218743091189573914366524185168185952056125299780994980324820555031507377735383891573778949063530518752477522111821995568795980092063722714677540680262438286063607848493937696614113490800473941970749858003075994265620029657745872782902996747623517771145916279557569876490302499707433729750149432957277706513719590062267982978770014253218765037692306204253001956473730743624973314413511092799217045115390988912331101496488668915086904800098573449396089426057741471485011292192747026962024410003089003829077121054229290574995321950033383973242003385212110357626086615092512036491616845267486150498738689946555697909406053542684627794059359296740061028481229025267204129226334076862651627646989012043260681143811694912949036613445646902974216820201375292513582409028235379069745961069650578443560334440505563627101150681831928072434512635928013046058551581864727610277854774098390218258300145320851141983094754535818518237564094615292916097952837747456926455644657134031492079822616660081109381989150226235938867387205688090784161687447991226595597302784140153183316788744850253759256026935104123310324358977360430552258588881068948639882837945214155444609373415763137452704558138850372229664321840975644544245735763864326730285192890759390185041037027058447869149230343495222783679109188658597133241737192536941014699031506718903773169282385316388124167452369825288191714397484996537087099336418326217437793376350724250501544484598575602199244423366871559487831384080820894692053010992416174343988786059694014030948594129649869012081658159456661134218072577338820753713958132732362856069974554091989381995238995618164085760916001250849175195655302704333934314370086704913487231878693417136220126902899240624804031672885591598389575030)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1034939117892725394407039342572738107093709634446732230096460209574857675579470709367460967587,156867321644046279399703091632855332038,1034939117892725394407039342572738107093709634446732230096460209376787269293809865383601091970,1034939117892725411596363219381800702406832129983614476204282113345691895631684042199559943664,13686520077976153630912421530936613503296590967868785414855946557874545419282450511955422625322330187205148152321919608602916544784643706381580482047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13696362793358158488059327123041067419233055446942316440958652691515911739315574079794947285600515353341063417918224168238800860039065319507271195431867814342291285229134008049899827769002158592135346305036146791353129172738266947414932762673522618968026621018072541901612143261630618471029069920590902598514894723619566046866475233214631009100810402799140455584272277543731611742743042102523952347426390041120607239932996488268150456107802443113454311643148214616072347634768620667480391532699687916535192733125081553474350692936104356395760694285816446560285194358634032069192075249005860692618640590169527677377303476146799075051649955058211942236943062643928589505196289305122872757432092791417767127503945818085303031028520245083203623863840370814849522059983880026958393608179344193961849278931042462197279698357197108059733274181695001854906273294115418028530822277768844629539566575225725309638447963018636444434221554212739326182846552344324709185145927995850194837452503076003588828204741544061107843795837532227815211117614315475380624908038055114219184510640955186811611860612828455460631922661693349574352545570115582826205212384783964579617298325295635199579769194996892869708210987666775092130321071621985979406558262453200533959055431477016786889750757919173868843633958320338359609479717902560934634859496433394514346028237958020367232900286731386754596541142458998151033590831875722447838406230644154667433355408593704521662713076000965806467155759263986908203523417222985660201018539837880488306338359094878414116054910918928837553196860437319146321797674353330012985356687602431972372131720950805452624503722014029400195026455660731421460779826204159137652529431033899326312416384249501423281418595983682639706999552071770915950657716217878683830222533356339696788173907627815722836278434885676385960729488873529476411765563012711415667772553614595650936550481676703268113529492473178711584248304476600613675092456824519959756529722129177292948974594823313270682142073515384062192616627869830511535338624147884046448636041316540871937344125237097881004245086388773933384427091337852077796241364561956368625907502118826084076699487892952470034193587853735898489073450620602064249760241467363296980095336661940829326375517964821772207448208884208284080941401601192867850641975377615363705848249365390743417188737768046586012597326977382129313177907683951739972044449040567102529728451445700316512955323414230590783221475434070431147926991801683755655462859705035021429175067980444018350286768937393598846600983253528083869296338154119375413060120901996246185430137686704912121741754723195651781935285527932058303413586115721334609061391736715729763101902240012350599181700684185874847297746373660944337140772806961224621416160451155645731125522603854347777323716831272771484)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126335341539639330371953044747648694713587601861173367931696802892767855103768261600327204]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 37 s19 13824 (Replay.Compact.unpack 37 13824 916112056074944617082843914198363335072617580879286224864470991797535579745031052091993522918650923708194161903843487086971524427044240481463386383626046598763632071093295307609523400240861)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109659830905438860842695964307631204249984093775003656 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13860
  rw [show get s20 13860 = 32566525340634699967235109659830905438860842695964307631204249984093775003656 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109659830905438860842695964307631204249984093775003656)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109659830905438860842695964307631204249984093775003656 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109659830905438860842695964307631204249984093775003656 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b38,b48,b49,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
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
    exact eq.mpr (j8.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b38 b48 b49 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b125 b127
