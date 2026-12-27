import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (.fork (leaf 4260103) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 653673446877058986333161201668))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958600925356526526474) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4342031))) (.fork (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 683387635040034771392100712452)) (.fork (leaf 4227349) (leaf 4276501))) (.fork (.fork (leaf 4342037) (leaf 47830433718279)) (.fork (leaf 48930482233365) (.fork (leaf 84114854322197) (leaf 84118612418581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (leaf 84118612418569))) (.fork (.fork (leaf 35737953378329) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 34636831121435)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044)) (.fork (leaf 4358437) (leaf 4374821))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4358443) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4374829) (leaf 61027123585067))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 34638441930775)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 66524279136309))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197556239) (leaf 62129856716879))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 62127843434513)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (.fork (leaf 50033618231379) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 66528440164439))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605909)) (.fork (leaf 68725718605901) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (leaf 4366867))) (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (leaf 62129722712109))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (leaf 4358511)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438643) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4391289) (leaf 69827377979483))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 101716168220809))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 4505999) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 88520954929289))) (.fork (.fork (leaf 88520954912905) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 4407735)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020))) (.fork (.fork (leaf 119311307448517) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 119311039013061) (.fork (leaf 128107132035269) (leaf 114912455598217)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4407755) (leaf 4587979)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4587989) (.fork (leaf 118211661586583) (leaf 1163737994057491022557568221270)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 123709890978005)) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4440541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123709890896033))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (leaf 4588009))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 138005152948451) (leaf 134706483601589))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 4432411) (.fork (leaf 141304359002337) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 98416558759961)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (leaf 138000722780211))) (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 1204235) (leaf 11274616843)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (.fork (leaf 9866182672) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13422362659)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 116562057658446))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 31072583696) (leaf 32280543248)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 2236451)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3121187))) (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 18322096168) (leaf 20201144360))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (leaf 23019716648))) (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 28925296680)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 31475433512) (leaf 32280739880))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25301467182))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 18322194484) (.fork (leaf 20201242676) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩,⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 21 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (leaf 25569951796))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 18322292800)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3121219)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 24764809288)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (leaf 27449163848))) (.fork (.fork (leaf 28522905672) (leaf 29328212040)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 29328261198)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩,⟨(endpointC h 35 0 26 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 21543698518) (leaf 24764923990))) (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 30133633110)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 11 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72022507954179)) (.fork (leaf 72018749874179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (.fork (leaf 4260103) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 653673446877058986333161201668))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 4374793))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958600925356526526474) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463))))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4342031))) (.fork (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 683387635040034771392100712452)) (.fork (leaf 4227349) (leaf 4276501))) (.fork (.fork (leaf 4342037) (leaf 47830433718279)) (.fork (leaf 48930482233365) (.fork (leaf 84114854322197) (leaf 84118612418581)))))) (.fork (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (leaf 84118612418569))) (.fork (.fork (leaf 35737953378329) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 18144022454287) (leaf 34636831121435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044)) (.fork (leaf 4358437) (leaf 4374821))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4358443) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4374829) (leaf 61027123585067))) (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 4374837) (leaf 34638441930775)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100609542250547) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 66524279136309))) (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4342085) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (leaf 4342091))) (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 51132727140365) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197556239) (leaf 62129856716879))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 62127843434513)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (.fork (leaf 50033618231379) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 66528440164439))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 51133398294605) (leaf 68725718605909)) (.fork (leaf 68725718605901) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (leaf 4366867))) (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 70926621089897) (.fork (leaf 67627415068771) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (leaf 62129722712109))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 62129856929871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (leaf 4358511)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438643) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 66528440377431) (leaf 66528440377399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))) (.fork (.fork (leaf 4211063) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4391289) (leaf 69827377979483))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (leaf 4358525))) (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70927023841393) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (leaf 4538757))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 101716168220809))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 4505999) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (.fork (leaf 134704470073493) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (leaf 88520954929289))) (.fork (.fork (leaf 88520954912905) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))))) (.fork (.fork (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 101717107876007))) (.fork (.fork (leaf 128104447402149) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 1084509830362490931464203714710) (leaf 4407735)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288719529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020))) (.fork (.fork (leaf 119311307448517) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 119311039013061) (.fork (leaf 128107132035269) (leaf 114912455598217)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4407755) (leaf 4587979)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 140203773386959) (leaf 4407759))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4587989) (.fork (leaf 118211661586583) (leaf 1163737994057491022557568221270)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 123709890978005)) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140202833862875)) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123709890896033))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (leaf 4588009))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 4530727)) (.fork (leaf 138005152948451) (leaf 134706483601589))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 4432411) (.fork (leaf 141304359002337) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 98416558759961)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (leaf 138000722780211))) (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 1204235) (leaf 11274616843)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (.fork (leaf 9866182672) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 548899) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 105565196386356)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 116562057658446))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048)))))) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 31072583696) (leaf 32280543248)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 2236451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236579) (leaf 2465827)) (.fork (leaf 2531363) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3121187))) (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))))) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678243))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (.fork (leaf 18322096168) (leaf 20201144360))))) (.fork (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (leaf 23019716648))) (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 27448901672) (leaf 28925296680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133256232) (leaf 30670127144)) (.fork (leaf 31475433512) (leaf 32280739880))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25301467182))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 18322194484) (.fork (leaf 20201242676) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (leaf 25569951796))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 18322292800)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3121219)))))) (.fork (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 24764809288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 26912292936) (leaf 27449163848))) (.fork (.fork (leaf 28522905672) (leaf 29328212040)) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 24764858446))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 29328261198)))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 18322473046)) (.fork (leaf 21543698518) (leaf 24764923990))) (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 27449278550) (.fork (leaf 28523020374) (leaf 30133633110))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [29856974738307892275596510602104833,1862084285640941804983915515909,249914984625692740376979467474434691078,26611551472501694385986224773140500,20690286321145109852730974383214623,3644649027684030516660369002528,180786690887054981592196098807461842977,2795589178279578608743152335584827031729545696354209435685,43567507215594198805125342282715175,252573765135816230549585931142220648488,42512821916204311943080085215842347,180786690887057399296261342489443831853,65041907921175605201674990179909239969990794612785,32886730854116157514563312765433374896712696565814,29856974738307891843248747082846266,22068687851214777970012097658523711,204715716399240931661029344854877540417,43567269502090665129625028923592771,17525824332698954829484502415052870,4753999269073820604872522731591,3169205089899514502266808701000,281811994949073091083036218040371122249,34400878286054996355003299541553228,139864739917,271180767299607057586199107654264819791,271180037251692689122361962511932854352,140940972113,145237708882,110339657812,3644650234838908657026756776021,249067055363634347733618774,281815159004971260743622292214492958808,3644650234838908665822849798233,252573765135816230549585931148931764314,271179793743935201530920368754601496667,1677031144523731615779733004460815425343580,42269670743487100654289191162679390,29856974738307892383682901658996831,2951377208353343733151826251872,149531234401,129667010658,139865002083,149533528164,212692057483959033993285391561339703397,140938743910,129667797096,281811264772426257750606996552715341930,142013272171,3644632100508856551023087980654,285803329829589708031888176537700601968,1287211731688800043706501192404475069912759643485245554,3288099320137791868688260272243,3288099321908733349556975439988,1677031148742581720629928332301936687190137,3268289863133344097525284802682,28337441763843861024892,212692057929625910616795628322530791579,736386377142014177340623246297564674340551140163195251,19959772940111325255201796774367612,212692057483959033993285395959386706316,11374605189409931896299552991606686322655662486,15482503043417529854607556004009234522461319640555678136258926930364842712100372025752,3169281252668872079474821173657,220668398984603230484223859161219600795,25962752021863400093065534578921888,25962752094399687139706233443357089,3624840776063483376198047175074,265862476112590165051119559366939251108,1889953982473165191694275895885923116807895389505954453598120790013197994944958886,1889953982473165135745915743431723440832286710986781412233209706226145546465776082,1455991589966555668760318743000,281815159004983351034998308820271501785,15482503024420168792023956136303736198315250755499890995613102649500939932963718107612,69726994937097757705919983750715378565529336310745173802298171589172165858331947784859113814533673456,8511596051213531722590187536501309007324188033405486278410746868517465169295243851144433590931961,34401264525765547754731697400451579,85177525011676074495445673009819381178583375841223177575109119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14963526284354502187987675237135661152060506085950471407558015910791183278213809122120429646943914441922089805341726198758175629523656663671335942611136945385156867406270606762445092247199878775127237626179963362292053096772585749387230724091981121457867128791591412046577936060744312105072707408381129246782276558198315704567867561292101438242336860223727070932928998789710788942492561514813032051749219124749769092799737465503161037195316193112573734732587721173977217500355756507008605562537204664888607054182227586243997036014615403622807411617777027924075834168215243337588983636210608883186188209914689989835413573170257191930999554485541965931329774658148135979511490549978644378698593567354507410784684847226422609619697829332724615089551593112540857258999207621149651161078530598464487717864582144015001564256018729789769224650740552167951241454917640768626134256302313192248785141002375568495032268297797539812848133643981860310985157510870608536294167334696053986138696112809381100299712189367539265341403443468334195244428902802800242763432161849792797146080505523395625553409248011823178534340259566936784535535814796268570567951088988134128243023236648799759377743068504066976706238344791210257292962812650056538246161679088196348794194009479255693730083144236212903365699828080000704917134267931845405496005423878035540487948407703508178197922610115913953182226973931258397264416904706211362364348934774785191751467427005689835382782737510592861243753904272250099195610650105098654235246361330955358192050614015547589830599796589625092651162768126705827810118425153319618046887974005715584252734324783324093299097281121371028717068830123891350333856001621052933741140344466673949638811194018742788957804291595727137644590175677018825716133626432127330388695136560198865172078904779075163268213253418602328103891682163798412083035080207445444248878272625422943358054406083554264161540604884093858321413219425692357071458033479996604425721561377808497548046248281815904575211725486609327774546763433402681617736664754787730923760430024688265167131204149464852039208527795288317487903625565059072487095544982199764017132331789837038560167109165272470140205479183491512304979246381674396979747698875469646919384377441847691463060974481487461866531019198115033111025800994869872292233844885022037237165694632699791898334286830339033312563291387153512924456018940225373891864821125613185533175492472009762028580746160869237233570196973181376207874297015341388091962190512314785939482685621095157986861851378470818761005637299432183076928876764149041141878447402610921815669843146606306943073430898542787425614689356021715792652319129681438707384490634573838312618301260950336175267174076794826068081088426289927016294218198039863691870104762683681731359510713519604484522859774552437309228251750138625881077556380504867186558308972157608729826410338123334021591459330528424954157248680812880495222383728091037995009205309393056955385797745576116033246677126399622429315486915825057232736939258431945230665411945925082861596314026737773419828938928974780055062441463332286278339123889421857514221467841688461535145409946536004771119402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109646286007343011323707789873,43162096766047774152942870219264562,43242750948432238402841872903017056,180786690857339584946068513693184037473,271180037251692689122488069898568995466,271179793743935201531046476141237637771,30830530399284353119650688324735628,3723878398533908730527130325650,38944762048520955705410162441327253,265862475835286759219624245176182510234,4575694797429831507103958143645,38944454997077333360948870497735328,25962752089563983969351706162401957,271180767438245461506337321580575330983,289791500535351403257753963260164870825,4679299418722177576979073678425696073935319620450288373398641664050443096416917501577589514509692261141910189,4679299414620782045928225030825532482342262420842812900096300539325486842972218498903719320745793185752093363,180786691213871151963536491380830638772,289791500822561956476607493682885169845,34887794776707811614253449079100089,25962752089563983807211123655054013,285803329997958016003047179914728379072,42594189297145527381072347183256258,35374632025900666463176820036080324,4575714140242945341170752361157,38944762012252738377101318684676806,244587769029903480873579303445681705673,29856974723800339286011030179058378,18590801185189015962640446253654878098484155703023239270695678458294951302496215276971795826676430,44542568424457712653901311507501776,23447356888771741744569669006987989,41945152189828673927506035142103770,2733473160643470340087429075677,30830530399281991810323858977592032,34400779250852148744550678072136418,18323802805698902202341068540383684084158817637728657674452298257317173836773635208218925565809380,30830530399284353119650679734309606,3704068939758483449699226030825,29856974723799453788243500499112682,2674044785497858175912212894443,24502874109260193320881697697501933,148460835566,22392612138036380899976930207601395,1481023850745307100354381416260042962178807,265862475865002157194043504385235358458,25962752089563983933327306921513725,180786690887057403723516010550748517122,30506011845625926320801136804270851,34401264537855543892709526683783943,42837340469862738669863241236419341,43162591934802553608735312398390031,5268800961895575607762986799889,18290428008262637982325357674375424099445690845637710448730109012890405983722261526822541417059094,18423927198007694862475046531011021106608359878285001246851799113379294716583551561198976547492631,45110475893359959425771834543510298,45434994447018386152554990564086555,138791064348,138790015774,138791588639,138791850784,138791981857,138793423650,41944676733798531495709248820712227,41944914447302065171209562179834660,139867362085,139865527079,139865789224,145236661035,145237971756,145238627117,145238758190,18056804426208788442041690827112490069833479572434076078208918056339396371051055139466055304942383,18056804426208788442063402175263129336911020038504951552017151337034850701215003966663779938800432,146312172338,146312958771,18190303615953845322191379683748087076996148605081366876330608156828285103912345173842490435375924,140937696053,140939399990,42593713841115384949275560861864759,142011306808,142013141817,142013207354,142014452539,42918232394773811676058716882441020,143086883645,143085048638,143084786496,143084983105,143085179714,143085572931,143086752580,143086949189,143087014726,143087276871,43242988661935772078342186262139720,144159970121,144158790474,144158528331,144160363341,43568240126875587017214257424110414,147384472399,147385389904,147384996689,147386045266,147385914195,147387093846,148457952087,148458738520,148459787097,148457886556,18457301995443959082490757397019281091321486670375948472573988357806062569634925242595360696243037,149531956062,149531693919,149534315360,18590801185189015962662157601805517365561696169094114744503911738990405632660164104169520460534626,150605697891,150605435748,150606222181,18724300374934072842790135110290475105646824735670530068817368558783840035357505311348230957110118,18724300374934072842811846458441114372724365201741405542625601839479294365521454138545955590968167,42269848960903835281478738002482024,43243404621879115461828206064210793,42188739131948003989034980151104362,41945350216704183943947613135672171,8762595218031459531729805416698732,8762595218031459531729811590746989,42269611266746657269405941041075054,43567685481380364176538565123380079,119639282215865296166928737912486237040,111663914241150964783451531671501149041,42270799756893072633023721590887282,43811946032154885476094455557788531,44217594224227918884573400583508852,44542112777886345611356556604085109,44866631331544772338139712624661366,45191149885203199064922868645237623,44542132587345121000604190248211320,44866651141003547727387346268787577,25963197756440607443559670334100346,13484457177440590296931130749986668078579578986871503659880016306209823804819385756915340788962171,26936753373896771997326899487871868,37159692081219339868212979138925437,3644646609242095408873055228798,32291636424574613711617968346076031,3169281252668908119266956415872,3169281252668872081673844429697,2614616411533125878225601434498,2614616411533125862831633339267,2852329912262680086762054226820,4437086614293784211702045217669,4437010451524426632295009489798,4437086614293820249297304687495,3723878398533908730527935632264,3723878398533872701730916668297,3723878398533908756916214698890,3723869935610413541557664486283,3763492480381300689683561190284,3644650234838872628229737812877,2674044787859293618926168249230,2674044787859293621126533813135,216680227991626147812073671582868935568,4753961791930654664802058638225,4753999269073784576075503768466,4516285764802221305012859179923,4516285765982939033117443494804,4516285765982939033116906623893,3941811461496542637806823084950,3941850147122770305940413682583,3723878398533908756920509666200,3248480404358026903089242706841,3248480404358026903088705835930,4516285765982812925730270483355,4516285765982939033117445460892,4575694797429831507103957062557,4575714142308998702820923478942,4516266421989107470946063881119,215350837716757361801984392577199215520,3288099321908733349558586053537,3288099321908679299764377228194,4753999269073820613670763238307,4575714142308998702820921643940,4575714142308998702819847902117,4753999269073820613668615754662,4833217762395335503453115126695,4714380351523042100809141457832,4437086614293820240499064181673,4437086614293820249297305211818,4437086614293820249295157203883,3169281252668908119269104423852,3644650234838908665829293298605,3644650234838908665829292250030,3149471793893482829642153792431,3248480404358026903089244672944,3248461060364195340917863093169,3248480403177309174984658391986,3248480404357900795702069695411,4496476307207549781085215986612,4476666848432160529054062220213,4476666848432160535651939324854,26936159182022499016046890506032055,3169272794910591342927906902968,29856974740725743464459209144701881,4437085405367964597072870511546,25962722379003041012127721604518843,25962722369331634563314672255538108,34401264525766285732600836907078589,26936277996459205673996728802874302,26936278003712760627722096963097535,244597423605431251003163463579737822144,36348613619248818930118715507741633,4679299414620781997039361416605961522336771370108299845747626678219352563992338813797158749398769560564732866,5575692690974617825417313494770812951499969475,265862475865004575045682733644121641925,26611551472501989533895802172478406,22392701337419202919728546404504519,281815240302981611722361493741374804936,38944454997077481061004461380473801,4516285765982939033100798301130,2341300877963929563555027906908830953804747,265862394982955378107340423002442961868,281815158995077412869040008558193939405,220660610093619535775547870371511374798,30506011845625926320801142173078479,353584789282056866021444330250694628307,69726994863764960002842968331903354515507133327908195395842365352936687349059128194849144512444961749,244588336937369961579110928389862036439,285803330275256584802972368094839116761,3288206918668078472369946366939,252563705030931376126233574522846286813,147921341859502394917257416063670932857718200230996134420053345929566415262073382918146567112489505759,666203901988619730908945057669511005606127586245076872578799058163852162669419552126862933786649645957111103177167843,4575714142308998702804813321188,157130338340923956260304210153492876997173915685862,30506011840787713996911619969029095,2308629782568823610469485178274284269999080,272548616055587500069941495941196799461584650468593253375097075368527194241460861869298666,4516285767311230720409044390892,30830530399283615249872336041448430,37484250257423127868046414793085935,265863855375867962913309200399693517808,3479275619725248328983523385117586881175983090,244591987919657472651178308204752180211,38944762012251852933385782236812276,29856974733472188510733840984478709,29856974733472188510733840178254839,26611719851689850257485671195481080,2874788520043643710325391624171279861748729,30506011845625926573037897893188602,25962752094399687247816819930993659,25962752094399687247816819124769788,2341268975356205881830385713793776831861757,25962752094407951443202838046872574,150108592584285406841629918290788554211551431640788375394368760060365162168007283397521766593682019327]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 38632071173500388628796014798696885098021806211500651337390423020766749216678659350207292608823101240393527669382478747193771623432457253890197118244967236875451994195978433185415173252016886161037308213535421191101347457638599391816823062203907607577675740572186483972119568385668261699112223620080805170471561747013496893540903725179848860504719670213913125099143097521707211323439825291638494491773853776121324399646019142314768487490515511136101157057591390065183366153669326119959575443551937471551006906472395895886522912387896511344122111078035455488593837053236348737595968734036710307120902924409879020417964643537918705113571731631480825456525476374575373417045545909332887613126836404512932293523245309786410464632968729183654220855893850489653285908432497374432235937987262189571050193760275316256574866574180231954709304977156858420784183051185105464004775482215311717594174511796595647673838804933261449947911548393362581399023841987267687014230363840935504426853636602102835369949347339723100590186043871850556547625313742632731406253148240971397270120536395274611737038198252681843544803207226924733712501995727183093580084387753605073998620264401972330790079779608642730823691947987808517818427180559901008694527394558820420095824115235648012366142199862668163607262668680273151595234207093472000469146808890753060569019999477239092884257502250691523497543630803618337202822973435355397821286880365920815944586549926898605380604279769628569481605409131038274653724745128206341394037842341303222895648803796946229330497351223948224260119939593383876800102906464237968002699748071924256911978790140111487179126042022200459071844407429170107982128895035924210096433529952884637052533164065087067994988555357971839509132449420805177675021032053773140544932929724719059663349563128634611361209497204633880987566134833126649486281671620350153186046811663199460592607265942719171973365077808325521785855736629320919480080576018524446361706058339141930612622013078373343327868415050928902177180510050844022346253451295014533651332457870617422570641347316581396566106855404804087034103606646669633371889795566140174866598497830346093042893215668859113263205007810246581226100081154260798935591053972800108157961651973581090664016982469459042711729166737153712105211199365260143171671829954756335814023407050064687739782995109268691598604596586367805987077030803638841044329683616978607105532694348656050541013753478319978867931724503629816622177542716281326570034098393276751639977433747385434988606400183438241160847324987239342445824120282452962806423933015011532654143071636954004845021392121129468903639396219182402778549149263271916928052439717844988621252330173815599686890828631271810307335254962550958580991503533474008198863408511523108093808370433278880061407834993926746686767407381335272194335695179460974881254967524528120190745252462133998201080936475892893020559874555433233457660783817588119530041233835742004680787717165699568220081894299118011547310782440598439684740118870457584175568942367217715309007686196283180714368313844202166143999870855327705049899703788629103725188889557228816245238115832312921177089717984299183608572213146731341297518811665163079843812984120099124090373838611917864518986919210626504384828484015302607908051129570715172392868837525601943763944170592212908291288953810946229344204336752295228887731849739596804774041573188268546261982173885834370287162745961939557593943865969929056985366947470444253838703396548736708352617653643440553229909314128609386317238118560951300632279817720692041712146414315973830062831394043928002912138306217164547242546816231740877858723175380089726105679273623569099893204142893634909866391845882188963900534931087052868428608427230412769296617367082730970174223281649211884132979910595889984995121503722852854258415547561043007278802298125478535380379624400510608537801485048866516060540554586640383499773122661317923169671826327069684502660358195499218515585415082844545708816850058771448262736198579863910499458034128167017164604406824190804748819947205075844263255808281079271263395752986061)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944762048520955687397962955101184,30506011840787713978897221459547137,1677031144686099795064038543006562897466371,25962752094399687139712835882324996,3644650234838800511252675728391,30830530399283615249887734573470729,3211666673355196804509224523548354820213675030,61873882743110768079272927116355900239228074247995471080002584,3288206923538307164594506208286,26286993318060046824709804441834530,265862475865002155865607695309296112675,4516285765982921018718397142053,3288099320875715681430851163174,43486476661956663344217073532376103,151202217946676912803764284596382045071437887834550414973751801158397099781595215290640886337051890729,281815159004974888111430989679873496108,369546073282943220349425811689477051438,751327671079381300143742187551609514912241527158019122,281815159173344405303593612030386639925,36997412994932236667391094057833527,36348613619248819020188510105637945,36997412994933269703073611443835963,47489730822237565450709589855320293242477733425583309436134607643176473666,168821191800840131848027118312841203506587338118213,29856826164950110498593756398720071,29856826164950110480508988338771017,38944762048520955777469957113123914,5538277075787185123512037665683469942785583748661145868465412764858365663180457853409375984612263192708685923632068236363,1229689590450466052846996541055432160301826727108867795991806520008771126451824671046693145812220093469772,37484250253796350409202527539336269,25962752021863252519134941309998160,14808299225092788278620647887978696838375117906,1677031148742631301095789977472634523882584,29856974723799896564157659196331098,3248480404210543035688134415452,180786690857339584945564070951157765213,22068687851214777970012093631698014,3248480403915305045320213468258,3248480404358008888690196354150,4437086614293658086717048525933,4575714142308998702820919317614,18323802805698902202341068540383695604096838759653668982229380992115727964259611435823341324801136,353583896776798888393265819896591225973,26611551472501694385977413647635575,18057399242704628074136627897666859727570139779830676747814555645366604638424405086688095320478843,138253991962742876746046859520825103485,18323802805698902202341068540383684084158817658682206871872905380909634698784167587509645494260863,4575734691981878789866722366593,4282233123276535247531950838859133605558686850,2814898825899734948486219871193763530478723,26449272401930184010181749831210116,446104400660633770826765447,289791500535351403996074101564446774409,180786690877151461277913056608269046925,3644641772358171363418626856079,2308629782487614741473922008970908514129042,29856826164950110480566163481203866,121319087369427989526499044688662689905019254314140,35537218114064400044272287634527390,200727545634048443732645679314963469475,36348613544293647100473241506714788,993845963730354090201080174089524756296421469681980581,265862394982954168886535065768265520294,157129178440825475785569305188822543174088672089258,29856974738307892383735677410907313,22068687852419423748623281525494963,34400957516636542958292661924271284,134472423808343525672186717381100637300792832267451,4679299414620782021483793132664258719825222090116822033100334167144954209499330830600577745880146167753938109,5538029581334096752083619265476320125087493962712410609599448618019820067631716641522457723211130826898372235211611247809,33103021951285464729818228757009607,30830530399283615249872344632399051,3723869935610413561348873786573,353584464694173729691511836379152717007,3763488853013491957046961411280,30506011845625926320798934558872785,3644650234838872628229469377747,252563705030939839788697532302248219860,25962752089563983933305310782461141,25962682755250377395114879172908250,289786957275600183955413381805773591772,350936555684355638941192705867319153886,354245183993957794326849152608494523617,180789044280397931634582743388680099043,249905248999747460172139049569671025892,25962752079892577412450068075025637,29856826167367962083766625080087785,18724300374934072842790135110290486625584845857595541376594451293582394162843481538952646716101867,36997412994933269685059215350306028,29856974723800044570455812831876336,212690515951494842859830994535776785649,69726994863764960002842968331903354515507133327908195395842365352936687349059128194849144512444962034,25962752021862366931282220647486717,2308629783948037364619671061099467362276606,4516285765982921018702288819455,271179956003212031039719917882912281858,271180037271499730046202059476307809539,2308629782568754283408842757536114598483205,204715715834672573900997489475398571270,36347989616469661018706706166715655,29857420400348812579478538015905032,22068687851210498055109441380160778,30506011845625926320768148233295115,3723874771756359746468746925325,30506011840789485172573072236778766,289788985556178259666092283984592114959,36348613544294975410161736666748179,571203541823825927372968922925532412394625411390173321014114584743573311034221046606098480151216987378964,38944762048520955777467756479255830,281812643986184034713948628240204829977,154929522061197964722051639129158319831460158379294,281815158975264327168581900466495165728,3169272790188170816862733473060,1287211729547928504647561370817046115738516938911126822,1287211732447319389738636352083324209726735972291581223,38944762048520955543267370710373672,281811021314183953288591506791925552427,281811021314183953288591506789509633324,34401264523347253393620483181909294,2896650335486922270927977336381814061733167,271180036964461581656322212317681587504,271180767418438420582623331999615292721,3644646608061341673967591003442,38944752108732128964166139625084212,2308629783948027463517798767140080752792886,271180036964489387983389212711083316535,30506011840787713996911622384948536,10691910169163352806344408622477431478374183553507003209018,265862394982954168886372903193915430203,265862394705648344612942549387177366847,34887487749443295939819111531877696,281815158995077412426246040418568639809,265862475835275876673440246468148991299,33103002145452433817909320525550917,271180036974392908297564157524103140678,33103021987555305858152680596968776,372204529363633854591404245344308794697,1197396607302843642783419493070795664877457201143747915,30505982130226771129770626296583501,30505942510100885079679265815663950,3723874771756197643273661879633,4753998060147964961446329062739,5620277838513471104152997434859958932336874841,281815159173344404860799685675424421210,4753999269073820598275452966236,351586728002387962581041538487933834590,30505982130228837633523022038734175,297767842768886324823232579614715319648,271180037271470711399096540311254209893,122688148838,22068687892318255800852101250422119,54455112777958980425064,1426203646406363384273394832746,21905774902143333542426947486848363,21905774902143333542429148926023020,21905774882800077508576728058008941,32291636405231357677767748917237102,36835133924361464179372770690438511,3288105366537777359709937374579,3169277632975053047279622985076,3644650234838854561045811729783,3644646608061449760358647895416,4437010451524300507314308257145,3169277634155644652601455580538,4437086614293658086721343985019,3644646608061449813135206028668,3644632100508784434046025897341,29856974723800044120025480812860800,3723874771756197649870732563841,36348613619248818930112118437975426,32453915507237153225034192329905539,5476886125610784634690838173060,5397655544949697129464526443909,5348137943378281918468561474950,5516497788721093635854842369415,5149915193842761513585971795336,5159874335076400882013458011530,5120204632899912386988392813963,5476883707463961467058070394253,5159816296010221388152397010318,5278658539781617894542712935823,24502874092334789106400322591856017,34400779244806634040597222914266514,36348613544294975211994556972963219,24502874146737336648951355551454612,34400957528725801118401359754040725,29856905399157844589160423312758166,4575714142308980675212971578775,265862475855098636879760462186579236248,265863855375866753692341680591165986201,571203541923958477276022751294303514461968940849099881686583834430831579113928231763448924414077640971675,19983776342956023431629691417193557049031792028,180786690887050145741343654714395563421,265862476172011286936547585587996530078,16414829489969284127477428128339126327112668577,4679299414620782045934690718588323893727847771711764900391266753580581337766856272464601627546445505433769378,81323718504470181995720832235047730176529135912899156681573724110852780775770203734786471604863647906064887256483,993848156205877428237179536917616913653569662451258788,82523071487757392175651824714219156531602901080363262234205690768603944254778561957366352546727484412663318517157,84326752191326328996149098852446307947457628005324516226107260724229056727135163677023750808163716310552998843814,26531462013440085789879646776891724953758178613272419261651882291373671726884244231591,25802961178855437388284848561832905363767276048627866941182452637721582619932291044776,330041766593454182076880297,26773830569670458164952863059580331,8762595218031459423623622881809836,8762981469831269181649889574098349,3644641772358171295239509677486,43161958108293513674419926818985391,43567606300366547082898871844705712,36348603713315375554471914755364273,4728297049178066305686955455784187424462181810,41965017434389698994899431035885241410077246356043609283158967218520298931,44542112798440445962242664922518964,44542112798441774127815972010235317,21905774932368840270103697900541366,3644649025912530536666133599673,388070205934956382462776764,26936159162678652884555691091957182,33103021952493062383989320865027520,101212263873,200727545039833596032168960623320176066,30506011840789337598651277476894148,81323718504470181995720832235472763104546135190673285453230893136226619112927304868253264022605833271611534939592,271180036964489387983281088936362644937,147921341859502394917205531256589090475690660154299797354808404831396232691163585058080514755298661834,30506011840787713942842038577436107,99063207372,180786690887057399443330880924664698317,30506011845625926572969730588186065,38944762048520955777485337659217364,25962682755250377395092883033855445,26611719851691621198959957067961814,5457522664087674627167200949050760288019965805376292863387525925010018887467273669807064925886729884624125123878095230425,44708025664206230545753710174623828279460106253268530396194367491478552595324626678328113635022783970006950790672014148965850,289786876145961771415217476801295685083,39593719909542588444285720059876828,37159692092101738279995128829875677,4714380351523042100796253967838,36672854840491326939714692990801375,36672854840491326993900825030858208,36673023200336669751432079271695841,36997413005813306931700094663300578,24989711416489013764852949767591396,281815159004974887521045105129060308454,1481004571746467187767210688394810408146407,25962752089563983915312908680467944,281811021304280432974074240026029594089,4516285767311230720409042425322,3288119873500074831258585699820,4516285765540217175348414256622,1595471651057511637145781069908116348316134054427727343,30830500683885788332508126117271026,36348603640773775629360802011059699,2874765256281929142365813836708087888942580,364890367446768142612498218911770252791,81323424936647335099685198788989012130561974059409503575367408289837664773822031757592473615740104839170691241467,30506011840789780320482649636115964,66696020751470984332238641286424865389959195665997090630243837,343615416905822228274264701989685368318,36997412991305459208547197675345407]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 175665293041521383205240335736223035354518915105925745162635341545578517797355077516758016274771514016369490750344604943911358001952548523755972419239171886880850872296839734909502073130461439652239137673667027685997396449078412251708219566968613078920074875276625800087472553927884389721735710593164001244727997854284730710910297950724556649404382055919215575429818314789369798065444781057983717873557274522043482444908008217291685516903694889139352802320109132761284999595715861895151518223757009900677150844709003701040050592154006227722306934051780146735080408989070596371427814827719912072939855152012591322654445023729909955860193603988121108797182620146374560130666730694787085386569488997529566861789353326957604885031636373906393343871887876023824725164602890036457345815755289078937171418836758696145873085586283957158239336838464770881576148440711368363477156404258687828558661630064898312075883623763246066498399224500048207146814754522376845412026661569221548387824149898875238672114481821651374345299544429725317314175396001132268167989600836378643870980326131633397006627120377374183621161062544793705466417382368520942984237943488362308047855013207420284428644289086987324442722886566445987739358658500181380569399226833934833668935958322804521598096097401647626055466267913299978279936155839464571394583464805189262789512240401165363134744462143230707569569193495394086614006994178040367697409960403226937747289636174158025700719043093938921434806024925003152726910049357168102232093606283948707191318392825002710498312106375645172499936551429407881802398508202462367779571678228449667571585208350964559763687817233116469483686558993812873457091643618632144481315731742198473910749780048026257750712791200074461711166877903407807237224885717567773523337803324477191650232837388769850182511487310298173716552047160934901843296713532435741361407166193671071192896013369262722736393170496116919090158093681500405454774334556370241807419876636180405885885661071597667140666252400477016822351210406842996240349610608198682725106330987069085858734947893120261255124136291749428038749714238564987598048953173482843689344335941832549583571864402171021465107556274349144046721787691639149810375659863002732007118683302301707538802657184042685518085427483164324219322891908417362676169994366767875488844368514974864942324472727165325108633729346612392354887942412249572995024668873351662465508347438202619082563544877941138776711413807377463413201064579031692385363692857140627542470546692435459685793102311813751284857499496389261773645701622376494071619676357992792100977855054297643316489907560527072635233617931569359145177174488028150201459256534723068398166182399940544472995510983850312217226043388469997870521951556341808682467062497642375647838502144884449972896645689682443036260775226145884256374365967552304442266774019979942048563214642953508248576457072113981881872043700508391608503648422561193812630350039825405496286508347542435455858699890310881015926303129550172544158019633502242714363926476946271759157309493950639800826240392550318750113103261127895259029679030557645334753608407097933123862353203914410097704485279878834581941281246318086470705174524685602376164123258019243150767525352587628327784991538077476185463896670861765541003367935891402386944855771163544924151584796031040819516335260129859393656811887081438433124065550006664697799407008986969718111423992441594372358354574054805394092431324782836920989892435187569471224481108971836096939930752441240005828390347731063426250708943218184112781597027252085542745787547621908314481005716148521332431190319718701391655576646333033692151707165484112485376952341892835994722614607141398472538893758650339309059272352533451485738382081706282920365311520274776738937481596694522950746068054074228530963467302622262302326914639046171117436696605508945426440226261612222630087969878721350668406323555084379916547807160812587700084508612403012612291491542159222397719575075338104648780145415362257474126313784780328534894689423872194105047047764199727830408436229834037822322691940610930174710019526770760851602171983412704206552479409261338)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25800473008111698387069222691640833,30343732754501496582094242084230661,29856974723799896546138862640338438,4437085405367838472092169278984,29856974723800044570458016686970377,29856905399157844156814854253352459,175397146434560846171046504265105433202310553966093,38944762048520955777467745472910862,297767842768886323494886853526443300367,38944752108731538506212998047077904,29856905399157844138796057965860369,271180036964486970131641859677476361748,32454083870705731396463146419361304,99061634586,10142324025361441522943000325821980,43243523518530599723453031593023006,6670228798411354295501745248249089763760267745608138331680,269067353400718993574853820204169053580881457413011819353013827530275077762373128240567845,446097317110909466358945327,29938936276056856999527197572896306,2373971310124390039708249346681830655825460,44866740315001141342709766756210230,29856945022911246256150563133101623,19960139378827648578792758921860667,168821191800840131848027118312841203530778204542525,2357306247030429951114795390528,2357312293725581489278889858627,29856945022911246148009197032609349,40288013329350044784198,131516961423632292222240367039166577055979301597648222292373063320058818037288587216698048389476587084,2308629783948037376709519607059730924836430,1256566527356620074729188469239375502837767870899456103278297483600914392923311272631770999038731180643926,281815158995071367797147947480680502877,10293792992105431652181511940008955977615652499746686022306792571090338298762205984604536741610047496157468257,36997412991305311526497230684722786,3733735970368301969457898133092,18323802805698902202347402135106024684027274370210867058258414708567514937649718377778008908437094,281812644075325389539402783025867789929,16713943599744963244903822275417706,241809958526951638040843883,42269215117471162128203851665413742,36997254528935653899748888864331376,16714488301824730090027308998465138,3654494503766829551582275802739,3723878398533656491556548154996,36348603679460730148707435671459445,16227710467711493222587046312842871,37970849813664483375029323817424505,271180037251692689122488069902327092858,5457334272644082691017303032826283704067408747532425591527309341331870132476533641741798509849184590237051528759600551551,271180037053621070811828468729099589249,36347989616469513300632329734067845,225985960004859883121437423467369731719,47371563053654512604809,3773350051625434138254670108299,3179279078495198955583523264142,29938936276057447385418354583803537,2232718262727372800576825955385147929966923193778440717516412414232467459474370741289848739475,29856945022911246148011396324300436,281815159173340778378560815558554818198,571203542024082869584815411406570156938666696221101656172051933022099154480594781409416450196403988797080,114098476697,129130600094,33103031854804450847416890883315359,1104521098978861947449668380842029057175752682901149356,93181702348395664878327935800807336741499735119533,2248360270018290800717692245680,348932491296809660466281005539713423026,951961242420438702093376430255139054830927640877901237307016073096776139475231631643633484916009814529717,291121621541477460303176515840268506807,44866631352098872689025820943095480,136926061724209164176963477847140767418,4437085405367838472087873820348,116206206350148722013967285129876274927565157026399366542556334634695962762298661316947395725555734207,30505982130228099601593103407552193,43242770778446442218481327179732674,33103031852386599208192030580414148,18255951471602712281840619870492364,281815158995067740428888890052562917069,15253321441562593958898224837764952919417429886840969317653425946072732980963964417560917565839054,3773490297352181487535102891728,298441542800985743238490800279943419602,25962722379003040868005932969006805,122688935638,388068877769407265973049048,1263250449834642461330185178694444932929243,25962682755250377268992095346792157,17201523623840541539299230637102816,27259962848024734191474444991950544543749081177916971582121311945025760833836197418724,36348613619248819002176310619412199,36997412994933269685059221793052392,571203541823825927372968922925532412394625411390173344962645789457081254449351636703291110988241619719913,38944752108731390950274806880147178,353584464723875827563219733036420634348,180786690877116401986188172019386980078,281815159173340778526134768148231231215,127620492594212726163245535252710430450,2703769857682865580741826778868,30830500683886526202271074499335925,25962722379003040958084526076073718,5457581767096969230085290191546153605854773526117621959558998391000161614630435948573382724626132597677733929270819493624,183440278832886201201612417223698749178,460617562613519507898078975,27259962848024734191474444992024113316850523831471280289605428866610270162127451395842,138253748573827632040485981406441772803,2297891170954313393351990286084,34400759436557670040780546606634757,3169277632975053034082530236166,3169281252668854067275066939144,2009142084206316353665429595411869469873929,36348603679460730058631039705061131,3723874771756449818464516478732,30830530399284352705286530546439949,2069001871613459173593639282677774916884238,4753999269073694484289868011279,4753961791635416667837070055184,213357807742475525157982834647926576913,25962722379003040994113323095037714,10073617124970384787066873134059955631299182260786531034427984042509193702657711443029814960511475430248224531,10293792992105264770037731793511512200617386231118715359632233244151758490388236582135831775154684043343697684,82523071487757392175651832174917790780990682753652342639921220488089777595275549320228450739970641985263622493973,9927211731502707763149515653744233778404268362393258913422003086486294504977692216552378296778772504644228888,134472423808343525672186717381100619281996276274969,29202631740250463262393906898774063450391488016969111103373124354764665119041405916954,24831626732742572852825117608421145910446072629101797180556546432852130477329686796059,2060145019191591904061881325340,2060145019929749903983484868381,1229689590450486424202499109988650831837198782739868436150460783512673341315763072184394726021059335231262,2896565264570584359434665211514711220229919,14604483842678171126063670352779042,2221506862813097089330695594854284559914787,8921299992337240414333398960455116248431990568,9456006026617632002532508992797327201161811755,220660610093621954070521570096199374636,350926333013140101358080030046031255341,285804709508811731431063030512051754800,38944762048520955651366955906537266,980554908393378670689491457845,271179956122050645967460099145922778935,223313615651018622496990028979394504047484496518224428015572758653355029584432264836093752,169495393450287224308704798802158294842,11374643307681167020338084883143624603819317054,696981374021346674534600306441713573304133,271180037271498519054347108591663322955,2874788522477691342063081152862347763980109,26936109643867417779956117622101839,8762912169371864912962428359251793,44217594235110612588481478073161554,9456174825949163155778600932548077260657235797,10348770930216592245300972149808092814324275030,3763488853012987520906568308574,271180767438244250514482370692709619551,37484418632985982074279877377726304,15578158362828677809764843578234721,2308629786382352399864490064503598304466786,44217762628805878349397486129551203,116206206350148722013967285129876382788744389259502628037768889327142129665909070811039985122274776934,362231911405671037298512738395688703849,1365044000939076516165605926771487138382354615026227050,3288214185357366171002347067244,13045727514478734424337981042334009654762817746528887707505,18824324424095979590810715439765362,36348603679460730058631044003796855,14986323062072783755462690201622307502876849090187230232219760079285537721202828908476886682244984,30830500683886525986080696978282361,124955209249283256449122860358918005866898751687387763063188886977539170234971831941418061445764552573,996767506261729140419416827554299739851031915157591938,993845963730354090201972629828691740098415605212878723,43243335325048703648575686997055364,37159741609703309695206124794845061,1069699889406013868998261839753,81323424936647335099685206248837558277361606390143225777680009796679926734037793364552127013132560027171324237708,124955209249280769711457303084603839915484834449558681587214772789499493665875640086557788448580245393,83086567264701361609020360454845110166,223313615651018622496963069032727353407689098841521723727562512232659003961034779283494807,36429733317878731373643538887612313,252570520663333108910138647590993303450,36672904358092898354925688955770779,169494825671578594733259420500797855644,20689969393986467130371974276323230,154206026214182859140728755763786553247,18823977806930198898093036393469857,370205900027974678770231356408006350754,116206206350151208751632864117305735175349773718477630897864934828608023082672068526709308677492905891,364888988044835015278616128166884972452,26286993318060046824709805784012709,67492398958003492418669894510342459601040774165122519496166081634634586395280640506469285079348223968965875537833,22392612131991309025996220290668458,364892882297199150815139200470286243755,33103002166009043196203233568364462,103855923787075543592555339935182779823590622102609124077410223,522114914923042622279974804708186545985305976676981803415991286184068370240344800593738102840851621831136224756701108,1238648569419177269688437019416276032122859594751053014361803332237614633090569665350729562444488459753398,36429148956981105958248067685849016,69726994851541249503631006122010652387691254947800820046212082981853819564325939079994580697623369664,141577630067663713524520483509995575234,289788985546274739647263435732494718916,289791501119667565757524818067067639750,137394892148245466316869732586806952464659808131016,25111423254985698341095803805211146194404319159180538088331210,30830500677841159234443774994192332,215531302575405601540784089257597281338668368332429261,4040897443360881755720910542799,285804709479109633116561196507926566864,285804709201811064316636008327815829457,3831672420585703273945420019742591548696688969573855614466540440085778290398533590,30506011840787714267134203002623959,3288099321908715335158465959897,3288235946022119232128468522971,29694695637511465467954251117860829,25962722369331634527283676212893662,6253255330269811519109288883593945231851280385845536299001,546329209269126762632302446688593689638892361587204096438724302845,7185372117009398029274453119819309335642628121213823821926423788099583]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 997194156578768393878560109997234266341050442494391173680156090282236628377244879058543654968958455917965810101456527246400791876116356413960577235343271096484252596769064389890030854006284801465465994376781714143918261590256815484909556142463100163205474654368400332437112118699360082488487703386065132249676633055650383277469661752631237611116570260338801327385182153942563721621162929097984420156910616279711131876661820998017054308534438225313025309878214197811968809016336706139611105623900766891701269462161555810485087252306204857175790975316339523096238652514286182585414213751619553579873964446823498116341906634330543733532751912418233015298428904161621589609559734468428300487669049136657216954418084877867108492766783038247972646901431764519698938125137139768637693153541549248983806359198449211487044776718537020918936224912119435834293481610440579358190808423658211364809170924683152887660585585206482463891617768833867977004708016728711891878730346957413558329042094454814292967025515882713482698145032779052236430139702702076827151069222962124644958755406555453129037812393564270533971892745326523394599378498168647181934023719193207590643713012702615991487080685425168447633841199165757320312712287935629712781129279372749190930992309539830049654822496226247299105338155091096291279027211178154551028574510788598777000270628279400653318574834128891066540485514949016350997890381746329100918751176190465453230418147326258261029516014138121668530901941635311984215223082729551749577675525551571820049038305786954503205868240118215902481226032980241078551321056382581792769548500720214435856720692354004840128332612251208278584497854360734666408292298776817501506738399606768878793348857918978518935843773092056495886861926415591080525376140009263217314039810304681653134600921693632664434902422943489816267332673851991122648849190268119557321235261954538946456976346962524480260748883427702893684870273534553539471236894214791022248458668765501033553206480457093956880243446676313644384646170264630266645580050803653773709299597840713160429015592582887993101674916973147796243645017925028095232257814618357598917158160990853562032432230151621670471186720669580884009149880308460895809094470106360740304558719983412304200317821958821669431647605609032667354051865814657718533819435227274026171164197867601452039303362376829688593058838228989399528455432803626803033233185138701546737794373601528162266248218376650956217643430385808587302616429727692377938389013547933538639169028725489304665089247660156710785124305131948149300056079576505491120061073674059579842068787721499117735769789547478112263571070409470601599753267666615952893721131462081776399519470662951726373537241430377956589374756769741236540112026905796726140807453314598525599609950077046490316625932281877656912124853160039750006619999924911860356585281048908273199887485326390075644046399597857099626344910929389045846199036094200249077272751745899579432782088935276482551116755075920550475527733877146041570819030144094812108894781380057115626853868000423989585131574539957057714130851556799981157875018365610347173736720920367203982824546862298399627350578354989457290675952923790951546936426730541383590658325365852634152063694632579999248642638715785558234355965704035227871724883039746615329892309441878934595101790166449931811605283207303819602139833498862574231380179809589557998086092292672932508009063583879251581849461494702759534216993022788032236912717776165720276477730416120937399688083745534858719964771456943515514344734179407368371069854114663676962873488275371006466970814827629477106898348120254466803801116418528827259489279767829253481848969911428610793095509565130662254607688102604863393039621741933189879156170572904472829221887873446841622418341991505953477926329142091165491807941153123472504661301620210121698213924001043246)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [750430433181945815379398576720712732711729806218020373497479960577,676050796176311208737078253538281981160232956787840336933497821208732845488899036004341163065158411429457590145783814,2269384910301393550129657910376650069111849781466160961147454020400010001208178729016812443658,180786690857339587454879779502661605388,30830500683885788242436133570353165,2177945404801116462586411520497713007826959,271179793743935201531046476143653558288,291121621422635216531779983057375402002,204715715923878002532706965746575611925,36348613582981044305651044321105942,45369565804848620440066185967401205127812079573172798069995814150246707672985179678029421638830529913553104069668396857890843,4437049137593412180396773513248,4575714142751846661379248822305,22068687851214777970012095779477539,25962752060549764190503218990454821,3248480404210452950499029424167,281815158975264327168581900465689860136,137395427066677095457646972267588914289944867280939,447606166437974528901801482594923707482724822594568421091072645167,26936753373896624423361110571653169,271180767448148981820602349378037618738,265863855375864335250280540185618290739,1287211732447025380456542379216689491182803934688581685,37484250257424161011815332364720182,265863855068857623359001335084450584633,265863855385767855564563582384811284538,281811183622982011441178835392545429563,92809696371537385252465391826952038285651376685542272642062398,38944762048520955651369154661357632,29856826164950110480574959842728001,175401428183101427229613827673078337083423846733892,37159692092102181001852897859115077,289786876145964189709578563828674336838,26611719851690145459447255248672839,287048354194962735356010809898456547161661097994221189533010665374543684099897858194000780299676267152068626883389105942771013719,1197396607302843642783419493070795664805340233478871129,11770990589345520778158051133832090484099959744360519997530,18724300374934072842790135110290475105646824756624079266237975682376300897368037690638950885562460,27748455946243504961541209804445789,289791500535351403258168309819045746783,121319354978374359577964099074269142554329829447777,26937228768260037665020416604117090,58862568374311256329405420677104155423026272332320249501718621103188973668,271180767448148981525418415401665828966,271180767418438420582623332003373389927,10691910182683536422101359885915062646692799098317177624682,180786690857339584946068480707029899371,16994431118981290431883907849851862495764420723,38944752108732128910125143119894644,188998312146058968138545730008404739886275250491799331189451997892262737327155117908138109,2003732131537373706293480676285270674905220,3773387536591478903402006681734,112906711155229565046484294556570112137234322364555,30505982130228099583510535177148557,175391571084922353105999312336005791158009292396688,419654085315604866386165987188272514031374214266410264282566760670,26936258217225494326579274665302376,15482503022607273275631307312642474138804430950647936046280675057214338344466035874182,2823684200979605895124291547766146320902205630435748320266826658141549412576139664,1548334354250621674399268147596944152226225779989362613067407883750375420608479801149873035674,2268216445468509745927378902898655248616449212289263838411210633064829496439314033328162139147445774317444363403715872096941551131050,117291082230077993623536893053659784808824846064048,427425235276362523637182502288755312935400824298566104877545432945123680752470143316069368732083340490944112196189030213057326950116627545317034695089199564,17082418158114017972531920507531044045174110943126065711528457906212382875273465735707241684538822491060990862433150518722085148818512383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 54623693731815569041738161945726388686112896335383967338328822151970211851526087946942166655635752616781168091078375677913727654940803629284519244356012331216085993807646633444271426372538734070856239113430178768245811900910739471177902211273088532973311685060624793952925874454057670444111757311411062028924785611151810584611237229463393415740900413069111579283225991941077784714924803334899539202034422667760901579584162649424009351246235472488237329345990477766098478086008872267507069105336173513680911393887039303911172784480891037214474498984620504888372446154335141442175099426454701150626979264606973009066911709494256631120103038914740655633584102864440603925683308545366289192139848420471534225193540577353393046532441885944042637592991302644013492751956572588378544246867573094920294809001669065104094603109818758160340139700027525445045235472844422874563981547182395478481177422291821982613169219805803216292236895439293592667147969510426485591386499469492020516373059257155380150013102504779255739427717129310496261641598899128785057082654729809161325922200187195464270111864724523315281060558702663782919420101870607332562901773909929988089063069668752922012489454875715812494868874555249938351828751501030338285510037111282448135058839849833518529485925791329751512377566835650573790662046279705280788159856805943359375513539832451636100009698987375028441929771381741736385212529968934761398208501798791440695388590683002238159350161418492753796893453900211426204050047349379290864331356538993996533794005477071450317497990532103804662384815897827181089874697277910863107944100110683794335859564718496117479004949118768834705107669740225509295568296887460482353875090621562533381379906210126240941255583564040007478752621351098266681884670823664489572158441566696700847542031005411721786528414542106270060168704700338095471992982246577368761508457536331720167205745562758230669141530042633251454799384359944307774317722906212546249368742645612058359245755220306094024098304780395290801877298405116320012569451195159005119171923597023787577590135303797123323441703669261364146895570918808489846789107704632069140964427141607709959017623807133392175122385869476306152811011468746512170727073197160579126619425509132751143579570117756534940941574698467170489511310062648463638033127721136635675178062866367309660218211322003854997713165607527348278722650850012320517546875972387794993743324788204192923490211379212781119813907410963132153032456442657530379558160760388885431692302855315505299575536851273142571268927464664168571682540995541554109157594067798466799803071777164375331172095784466447840709210800418246973005230753395839125064397537988218957521972055104793848903342666500997065874733637826793319957734708441647181753196244284676632492167007763018426345601337946332681070837408861481567598930512475521416992454405452420078422331250226624205634978853707324364411907162036996647665830166275861644337816805997515907324762340678462571498801674588349916569092870865835204930195070)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [251787308693399508686817379562502014551384293899197616393203882567,9244551933682148928286625305112833610471177941378172263134,112906577339868008649890720396664200261695747726329,314022468269594011360068422537568032698906813878604241935808127583728086296318711706010033876120835758022138175527935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 351040238139665869666126034218452997269094956001295727006341591778525230869724044544980541451691774789514733822564146995784520293898828109501711013252002756904101113378977268249220354800646832880515737846661073818611303991447455738658290355694898051535205912186522144517910622387934970617562044825244681234719010176661406030631847572541983126942627333806656713089860503163674723226684417651946108273088720193116562725848121151894024344147793620313604106121828050587309631441058711227720595276712997520864974559112832708961138460601909192912020365154260540345409111762486687027519780447150477302175826756396836719493470588647929922875968918737161383029616097254738168359710226231049541896508477309635772013955351558930591540771687774869993866259381918587566935174869959886042104117324884834179481452080352296905809320251378326208977870563798770476097313623827113805782735960720402968827717555630263760066957390939209963300071623554335885183137339105698352934499558178107397787804811506383939051541769788076690742501000175223132270413973445566629802958905858157447256560099996742169312433330147474037346573970438072582046330886171096243768835001317483893806262639807799508199553673410977550691179438937661201501110259458554800262176924239013631466117290031894907158336970816195626891246220936223556908170732436668644771405679842261851215190400746099998360295083939652437148055167933430593749331437837584822551070041053169912086960384379432405575660244176305119386984735684714577025287696739404104105461960007147256106953422103156848275285090407600687075258930740933222769958834640085879320411909507699416394245649918747318904037174442862824467614511291732105850409097910236164457286867331889960772846144619287768233549748764997760040193733274112311294903196492457950800681803514657377410545244016294868908882518497831452234466628215723564465559150482699361744967400175510857206701203826622447418799314178749166271940821408316718760666056084641666194748252061198664267260798600400192490902436309675850343448355657736716316342590525548667789134798798726169607208584316731507747987609333367928111017547382726435293199289443203634120111620310727525480526563243943977873646385210179279174913617909279102923247089828256807176484603634645916824303174216884365911904368466534292653806095795090332919933906599776982491466874655724317457002787930258461298467762250414851535507432426346833212793226757216930739555247698800801537752181863744615561308444749338690789031783514148805014456828445212785020518139608219186618065380528651100302535621657253599690280213799987068038609930214570658477686691970352458498781952621806638324607125369626097724722211147345268355425390339393901007981870516583187869122986769393937273077029811943064203553622998037174837090833117196177719490460099978665656977)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [343615579333458902830439810956124036123,1039013190634625883171482557994706653002196110870639438748160386793208611975996038316308929899,29143413021605182280621434590911953407988702624692221357024609256220516898220284583281,22581427135289880747379,199442100303348863673100305463011460589543929979690721754655195237211977130007392372202869,1633829685685033891210037702376027351054383680440584060854579290399260096519751625007298059639,252563705030939839641123597313348869497,690848944202028469715344051736878772124002181434245479458245071416645929256066380490264081136244893213410538719550842,1005754760285669292350041827904446195048385695291314284268041572583652780721073802914686382811306716044667,60127369418426118514497741225287902744521258478950941744128922924080543438220340336186120533765963133760454532481,180786690887019920381739585985157635458,3268310416200443119517873315204,2177973983284185192088931761632634967268741,150928811606079036313417842214511172471159701491845977775408079241166656588356930958146345245734411654,82974010020603069765161281831922209139872497457473861602414742050596597965618110133453990601586501234788699544973,2177973983284185192088931905767614252424590,2177973983284353555562970637712553850805647,5457581767096969230085290191546153605854773526117621959558998391000161614630614354534970969611264883423915116162867338641,37106043592276694334263427879142397820604525390022110166295098814795628858454403969802971596245184027629005933385680975043989,204715715834672573900997509266607873430,3248500954916242623680628399512,289791501119667565757524826864502840729,353595011656118440685056017081438379418,5659251085311665262114266297572489039254067211502293399483315637279658111900935765872362875253162058399639291025196326302,10293792992105264770037731793511512200617386231118715359632233974902577155839695683978248133296193871309970847,8141604117560938647612656664960098464539896412902682369441,354246563187936337726579473214343552421,25962682697221200165817739172126122,281811264772426257750606972362654227884,29856945022911245697644836249050545,3644641772357612848886253526451,993848156205877428237341806108847068824440280237317558,10544760683956446600359651785646172959203456650060963978679,3644632099622890358545768160696,1039013189845401786320979957093172292622848594955386075927226069134983234437456251940021313005,2923872924840597328651607569360796778831342,8141586158628819130934744450660123121291832237798641999343,21905774882800077508576728863317488,2572472059764029130877638503629824516729825823842328291370202866753138589366323494716150518571100585019388296088051523065,36348603679460730058648637263879674,10275854927048439725123170560677828730922073363199525161753298084792929729586006353820263170339350901553110527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31286774590848658705252939184289412772789983048641969409000060322899964652082280012570721098498743250609225617853453719769791083776883256203469065924352449264150480131683303256780813636263208093663037816937982837438086640849992301263015202959237306013349300659456926733545991116836620717089869835577247028974964574170899026890311168234179645762364595391276610024725310759019749989269865513381439628067114332969854414270082713313470911704851072491149213128068918114227294905074867173435491693865669224932873786994469326896585901954382761159219758083376887645216894096672214352002348335827354334242816420483129080526994434572444096483149262503645895727820229400115351140180826938920057446624379119826054630466781390469558508192135373212953737840928629019578768184855560581252053909589677159704923582987169331834976264717081595669232954078463638455883804226078943266662031496580283947489004755181197010617632018712883264202021788621740199921726387137662855629129133440348139871189608473142192034712883229370691502730377724555078176270515072459138435638197129459754721487115043103369619566518437724174665771303329986780153636332518697503487375078864345711103768153465333056140289989257478903643652183937647913658341105893974471356206864654608092044936298147975464380092512487128661533352365780648060059252640775518852330472458188768770896331584416253549374289868140673203838462025037126661887083834323037706840021653693257966380624360330011364726088641286405910680645363398671344687258494435892541550498918308873537184835193341025857953593455650057383716333796972555109991719993534243420882663592365487354209168811612913319160619752662926357040857089990356991380941040404951700390849478453467332476217999301825239848432189827379773309564656860900887352480375094534364948602095817650958534829756353260167710774996990708240486523804700364730052829205378103578186006407524252495687235514671086560376094808116194570537701478593379058644172728425180825971926931364317406169681657734476487447282160647964836073576079025233730886822821747572027733920473041455986179096078047225258067984119277873465356444663124402631787919706167030721121325850109938496300172584977009070151511444048868776492464056542919748216796521956390388520329022323106578786951994573543010365816476731582356673698542071913131630067228825477020164008305637712598911769349833936269821838092034431727990852401754778140331186981371319805666780632929866414860954480366518246217044144123965697594705786082264553613488337285207218056873511506210857478143267674597428758312509766526401631550427809669812127662633428964022752550192651749842805995669579587142413784525822585306632483409865485982850816091865368675481553202075840361138031043491103351882762688265805804478686615517249466400617404311430692678135890893994073686158636346611504670722696946994528854977381415199081924355717318824938266684348387229650978181870715752224456691375390302761595451233069557730601493227032)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3644646608061449744965485108838,3169277632975053031883506982504,1592496034794521379358462049445656991683024179178839667,3049099504547007381474554782094345973374599,126832664776050022744260248668600133376812572626389901846585213507781863449154092229828232,285804709508811731431063030486280937097,29856945013238510939116907483537034,30506011840789042432707510090342027,271180036964486971459933571157525798540,303082807254490927408365871686605708942,21696115886713367581569410883856090192613504910596813965336211,26936278030309866492907713909137045,36429733317878731265539546783620758,74125583746306014296586458856075011195848450563143961476701867,1829385139413144555491808488440290188438818397921572673087810711870567964914844266614742949634,1829385139413144555491808488440290188438818397921572673087810711870567964914844266612327030628,14986323062072480198589800867522105095856526607737331866944285056418073225951369667420369560608624,122767958524497757786840230776024319392942790958227683171108399631541009213847448145005948111505432439,1829385139413144555491808488450163618056713088969823839162569868963967607897627054255303139203,122767958524497757787018094662098414393148087177781560629790417244574722197833628131973203856459931575,1829385139413144555491808488440290188438818397921572673087811360947323213686483181260930916295,5376877839217897864166944107191011970226901635201972085608576015418056083316765261878413626670608274600245543004467732438,122771763267713715598002282614981090047527071728544375701771876835411556770879447401763854889489899510,1829385139413144555491808488448518113499433789294956091499985543794603367009276497886653784063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 332086095316162691510809978065273047033792243293890998840459581543548738776468565450218550886672518470983104752421199076684388966166204587571952958298055294807931223401237226048883156293608357311167452394194794617696311474786412872484404127983927068046464221078435848330536505543433268226006279288637952756560458137965598051317636304504885811394391555221214794328664029928697071878909543881211984552250815958692910868706519055294615584024738644916787922827066581438942243534521413166220425314458102006995199566747298022831961541448944217637272227385240642053361168087723473704467049822747232917065974967544463979740592546879640298733232679485606577467010215196696353827776772143160576729093770507683193647204000968355487500455494087758783793954085065020403339341309434659092612090051078950452150636892841966577275910954894296249883847316062754557560470275486282186465168838930667042092931242297576788652452073256161156018023694623257601617153146610111393131628270467313209229755066846782116107305804612504907547143983765225423899146737242340496087347448674770972843188373514660721854120668127692427328878826496821348690532532095602068931022244466595856664753310993844209686902435514346694272962292868742481998253828632509249764035188039748260848021288940030413800164682879268640982817391147389678720752178425331853577139874414201491650399113215813599547751926327003257681880247830473217861075771532250808094815017680038064858048930140361932552657523623440603548705192998291660850137428702679776357348849754735178282223988826471432746419616282837470261871577100388202385369335926556359636470724874260472825504691554967232110527049376647166275916823583723348287234512780834760296197786352099074462282525201252723610663479319931448878786784309138450550223618331290688822764112301892292512324487233738775594521768141431541671071648797371296260072969795500122517865976861926325272262524310993582531846737537379507029465523782693839965854563094880073857114587194580568906926104569628021498151179181994307155911118820409457914399796751599448254334393994991292332447560938849681588858062585690977210546786710808586667649240163671328551064746840606608283791131549880810344589689400790082632614937087330607597096386625470037180609597382286723475559271490771985591167149749012463875406650421646019917581397975792565879857595009336804889313061480613157965833447475091632894766903662675509857685675706416379496104154550718930652959779785248766226765929272012947708684036221264589543343586945135636078627466278961300799309757927619338561341257981320485904683427775649788161934519024186344577964719248091677948053987172199007786564240381312075490044748365750627213457730713803521441972267490147938792103018684869929770053948040391249583711319913461837257894493547327542998550721680925715190902463855923248604722217249952425)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [223313615651018622496558653374058860893410448965035726695289393538887691029644075514044519,877076629774086410166747934271788569830662515753605264844727099496,6770979117944514928191076542333282141483838533052310572796582888736026945491717701745634208159978232458879229,223313615651018622496558653374058860947290534059119834299414087357117360730377784539029914,223313615651018622496558653374058860893410448965035726695289512385967165704608982528795082,2009122807885328968551752281799727373197772,1383005125801671045934714585829428514612259402977550797,656357158107653547871941337853401700005858077000836676892016292649664773567428675769398585799213234005184087207289312,122767958524497757786973639547192589989622568909181432928306783361850347479092271723011100686057316847,1121653767938955209359599529885855183708657,204326041660735565129765230125843862957533717816250143051896339021625557177860970861801332672019510848637276713566588810797823337547943748095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3159618326189519649038460912120028882442463637516394763808157854460806713693586377345151060323101218173895278570021017069275912367142574837903834935164780184568526649469218964932793290098318478730013848361908749847310732899709114584504422834523676569796521705719547506709242932846966465118335429191950053418064301850024589779611318379408785979842115564097356025543795632820348608585131274708344870980825332587038593578263119786700061419893700415315782048649313718795884731191442851445243874589629276723427821813392258417287604216232665741600362692550006296285143255333093105562288787491207249988707847800721227724707624318364668864348864319391201329721126772360688459563627289696009217258585520642283802872181939131810029878934015485257951096079091639838244344863967220929526569005910639938904322905115775848290833815027221422061096226125968943597797613581729810266755013410876465497709381076307496146860410479974413502809432542951532685060458581479875814451854326166126643310261404395287234207847148488494984855477269892427547416743547780296690474567191763335012840045119527336963713194900090065534121627586079549511398294542813934689936809585268468297434507443253935752154350936693573340028164706641168285419223264785886229126260198241234468307182065696125202758921318833654360281044593413032540462397195199067736142144714417843496117127148475653577537658476411067892839199590634099993278816518027000728852718609980574820215366293462991220674209925962712530565942400583404671215520626039661777060344442306833200413469043747310478701582565655862672100037384018732631006650174000594574022526008608173975833521018153517127154646159461056236294441672060295512653994236622366958545689277976682052326865419403575730781884568976569629067795464941058552173693360257198173890690973739733714426310474266231002255585602893322489137423061747203838333207870638048983513381013566606658322269137202814557755412112367025827092561241504243599466638542638700582000885499400315904631561363344420746147740181818012540354006934823307046565437308105195370277861346880564582128319896201742568542119910541482674257856654167451871186542416131759160737593353620957605692246616056737385616837327788872500598963140700815735533174180887394961599955296019130816052121403398962696964823986943961632079678869089831663837203442567725017721620721185953258125019526845607900774010635486421145068095873352393809464359850960084481311146252820097786470722949180357812247995845917378606873690857494940041952942535849762165548341607357321039931473230079718765699232188209736002343143589330023482614816986841598852322614289206829256378403620520914694623503144169413447097187880828016865526111504695008506343435414209746701577614891133582007631238853883897808337213447571743427442041367109064545468414582537407603130107896)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [281811183622982011441178769421579330482,27259962848024734191474444991950544542652642695927212731358568543095340573298893366245,271180767418438420582497224612979155942,34400779243598298606864944455754727,981853611866764057875237773995933197411611522766054376,26611551472500956390102677898503146,69726994851541250900020620474308155809890194638027075985498296759551191852716566534822423402411271147,24345959509686140585095252131715266183785470919338762300243593330417404406028384674796,126832664776050022744260248668600133376812572626389901846585253160549484912960943343903725,199442100303348863673100305465823651251755820321648072498905588211211075037397106303771630,1069691426925276478632840242159,895967623865973225473998268126937501195297636252883126678200793612288902180636156203470600777777645986800,895967623865973225473998268126938495114174733980526010251946875364864922837226338894432659517226931561457,9078983915853713251965163231177689659354117068610729658350854059313489583593835839818069914526706,74375036238673618960098617189807633689428927026059097361210196455227930882355246640767521865748030451,74375036238673618960098617189807633689428927026059097361210196455227930882355246640857613652189094900,74375036238673618960098617189807633689428927026059097361210196455227930882355246640767537261595173877,12316339267171342595595118004590917083048841110307531512801838996169239431932214523999864819393526,12316339267171342595595118004590917083048841110307531512801838996169041355480119173462017674683383,3169272790188116745079097402360,4991224191936219435181079527578862675425704101457724420776213949371774793647053490683299810946520700766233593,7339766774710052663082993812518115851611672796422307885105227951515716931877758140302865344093116903320560634,7339766774710052663082993812518115851611672796422709717696007314501489357335053168573283646440866421279925243,4991224191936219435181079527578862675425704101457724420776213949371774793647053490677253853610816653767058428,4991224191936219435181079527578862675425704101457724420776213949371774793647053490683299810946525099886486525,7339766774710052663070560306626807169359759416348459526740281096843907947539987764903062625787234517375886334,895967623865973225473998268126938495114174733980697649752523854917001057704267173522997958298911495005183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15582596587933637236209551065040966269463705576588296683948677079284058757372712003158070122992008631537015548811561394925367355104067992203610721343185579427772590759450916063847448422878968802480170717269047884948199022161370914963708281483312213103072053992233886845917685241266038075838057380016386815055674778660945157498052775296482866208256228091769619600070125743117034626787061909340654317809845166821526134249957191143393247669675210873972218859290780378190982102910937260406184711819522310436195685024404239015616243793068488574812981349691693797221952255929429690189803370225136548915685394358273453315883189091558323147458548525699098497529000786027707341228360137456956211384834410463272258921795726880279084901106069487121735479419226698156662386887374359285006811358534437992750419401654208188546496481442793761901124229033792188541792577541038128719309585458688453083563056322193157195862851851714158325946364903184262618613132424715529131250710110863235907468296641102189751079627168700847079049098612451307753405992291948786756222204213645257202780115804874199585219670993237875103879835587564156167065087340109434991564643081789425185977417695630356827854719361539973859456848343488762338391370728007936837597568462563819150487331494262049144949678060375198503813782419999946680627883266642379178405126966165598165765624327698571374224236987370512325459519541921822110840026589400983201879130163359174482279790288132648381547795170502743485962498329762880910579213084555491034152772791419561827529165441519813596548893908286617469179241513235528396274484438494392396780204215102444373544541007716128861689437064402620809467970693691640560164192460957419136557751450225771308823968894212594403954414457828706810920544326194365829093155616331237622446585750003787260143456293018819983526272005784150509650612935945734351994971073026444519096473029942319206915785807380523336483683562572141602892159091512639639432357842493466038413956452498084556955014759497077612455026184602550683196814251770070388783795940929831120801791940198364729449071645387614512904711403544945331391855757899637503974487936114615149701679441398251971300987099424710770309364413314559626503104980790052113060897678214230508274720772428547437971135589585348811296387712456981934744175703003831700597769612448881472430477759058929519092250887771516479601571395981220207587793433187605092691316385272273354276272885600762206598830519774619636954009104866102670593033846716197892555812724483518871317293912281010511500578522551008445068127317231829244343463203041898090492388929899722451101433691739907796765602402929120434691000572732232648497407377236867355770731277997058138563912314522947266575319081162923201458738740399812288779470037369635529000798097190649756166335961942041827522200446872129609138834985177643396782635360641416898771936570236269949873738684321249628356873637)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [7339766774710052663082993812510705158894403437013328768499167726772189186870003893847555447323447520393274368,895967623865973225473937559725866134186807760945587027537211797106182044515865287315298073387853047505921,7339766774710052663082497582084834608607462438279522480425294255584624608163785912061009842927124566226609154,7339766774710052663082497582084834608607583766267449596260252331018017073282046479659319098716675781364392963,609280296867214286521127872018904135183801770197476125583033929361227209869383818896512252734524948063236,895967623865973225473937559724056441080708500796109414786691279703280678344228054385193617539998832239621,895967623865973225472480506180029619874300466014257289733856424208771807269485109302826742952642440438790,4991224191936219435181079527578862675425704101457724420776213949327173303249992244400228374527337960654873607,1388506263144673708536330715349041385055240,7339766774710052663082995269571659877880712518666627230462795917398192708123452801495065034513712946675295242,30830500683885788242436133569864715,109371047835201809750243929214714171758639108116725023024336567617486341611007355815991609658349560844,4575714142751846661379519194125,4991224191936219435181079527578862675425704101457724420776213949371774793647053490683299810946520700497798158,609280296867214286521127872018904135183801770197476125583033929350335515671922218233200425781255133570063,4991224191936219435181079527578862675425704101457724420776213949371774793647053490677254886700546774660129808,84326752191326328996149098852446307947457628005324516225886560410237409619339447413930323227213063514311899587602,285804709201811064169026026941120455699,993848158881901505218739533760214541955515054213407764,33103031852387927499872723498968085,3479275619725248328994404160306048305324991511,84326752191326328996149098852446307947457628005324516225935600267545118062806914518799133121088863166221774857240,492563410275746762870765496117558499283118149459566114767903915899741958049967107047369773001935915883596883844768793,5538208122276341421974145052985605989664628382005988040159214151170279015388266905115690283479102119556559550924766422042,66690577303360200516638482261790904947753847081882024176362525,2384782974058681665141351010199418977553503505122953061167274255615733523085286715498870471134198140369149249748284388574528979182622,1039013189845401809844340443258552301947124187812109403638135180251899391901634125666046813215,5516497791230301218431796683808,15253321441562593958918126603210474528728974604751706952471831418055647998219304027929783772455969,132937729244489079927405699498282624034,676029001627697357432115849486906585117121784042034069467045782728545799658978300166098358689014569789389138486174755,3065359284055871379528296362861556567109854061060004357156,20717122002939042321326668078687932512381264069633071316912028626375959412636049688488222341866627963689577229958819407392452028399723557,7339766774710052663082993812518115851611672796422307860585299297661495198144205705897918406193290948382925864,36997412994932236667391085199467566,139213606577682076026877718164925830325994923631664,25962752094399687247799226938991667,100895451276667638543115206693608792744336106375639298152872665056619058463496018971966250661596734518,1104594173302399694053634821294227357238322121123406903,609280296867214286521127872018904135183801770197476125583033929361227209869383818895774220819997869057082,16054316580032935239809022737379324442823139014589029721764727729627726538499163028664449053041725,364888339037447930774478480711613064254,30830530399283614961624373072929855,111831704900582698165162994220552833547428629929474420283749369908500016395681723904636942961057801282,898207368608151029684859385823451593230088238247037234804746864608166114614308001140823063427933364888644,4475533819449107346142040647921916456190194405046912484775686104523991,1307903929471516117410620463822377633516432725104392200238023770745211744744845760142206149995,12874099989081331051842823620967252678876328277486962025860,87771946927972053734790322496703586981302239285829521181461008721441332854080234882034406637720151500,87771946927972053734790322496703586981302239285829521181461008721441332873925961874932129090179802610,690804753951345287136453470767646580692183873332340097801646586694645253255212044380290818704903461372413916368872947,84327963167561112541611656303588097374542122322715621837781696395833501286839042773533018222667900979862090917367,26527443219767587093284289775306340615184902513932634292411616077977389304309974135309715047196822210705070387659320596735487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 69558300404082479353630153175070716579189787478721105047392301083133293653577864392259543212944144332790743592908031454329805534921754842735017060791390748347731178029280131339015006581635050007669361842715632277203031225162009585089977652714601589760434547093198332454017052374908218946475318229086793666859631778314758876121969624205820972707406566032841690166344607356836634163568424228349489350397439056856575069394550865205777689085218977972162676162736479586643844629029579594694816095817708524380607257914867958531585666700354524864495328843336849705810183703146146115486002201336613509844644161118677879324665911346961633432230449861652898077443771124525363602906663191050281089622675682066554865171610329235029203549902790054933562006425889109371372181664594738599851869738449963548093699270443127248017880595026218157817430065352062520779223382218084321103456254121242372256232640693788501777779790998019039042025446475758872308574092599248086800595017082046714491593425086836120999558770573135992893823972040044455577280257302135903734332457527424247762959900238135104088508085010477385798173853591590037606437236837611716544607763119688785964337333186513699833634478234675315730886631111166753407888976603914081610713395222763592532220918682809421517905658634363377058740056461956617552799070639394828526269660328184865787996755483257144504214240144326386959268854582517783308767047489626956026652660636725439448758372954236044559453838602053888278417267867692417523032113116800575212323821092625209084785789400872106635105132068995990458305189778507717452769030773912960369261752164933144585920596430652032057597912435810550316334436603140114757730051568667303945987446140907134016536867778013513335620493509230652004156949640679181633550505869475808739003131605956081279581742058559367263955043307342645025213342146160423714129860875688585195919609183103173322738239167322620210983093092195809500859605401721660428597722304666863462557724470539658101976021230038263902076651260892149960321665798750941227953763213654625681900845692834602200822318684922114462087691621692238284069167444975513972762623042631869099923255282638034367378348810695857353529140192913855874903325491054802758758392057882749273543161298302571828996037695731246448128833713719140811382241283629214189064864671950675489277507554754091648963384764508754063737037533452269322037738208799005669528155592857788843409007066401814049142305026607012032761094215659741615926655083760652209959208539680740348607263234271284850013479512375682660356978408734167250470981234910746526005921495274865942286185292044059540575054212198452556466163048851421226455008212497149493545875313548991142133332747617959480507998649877533780138392223276539524253489190809215428077441530018012566490701721904575284038329879152543936676481570891484891948658935482621022979617247678854772910924818501335199405909311075292672369640483624825122461033050473638276521406524320757518606719239605303844935786357645670946)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [83129545922745052621674821061739943766930245695290607853408741960143183466870241841146945972988861347636028450489,5659439476153791773218000006732967850907572749006453334959211900069627126089146950543768981974128855110923831463306077916,42269740080219444293412437196154664,5457512813586125528547397612206785330146072341785398394334529018340085600233551611857463472914057560171637228286223951658,4679299414620782005182034159222304164343442893829115028538209559310908321370331225595871284388236735423817515,13384332785132101193666421934063019538722283938818970884680560896008394698388311989530657406134062,21905774932366479032794878293681967,1595471651815824086181754016966977393485680878293198643,609280296867214286521127872024332110344025216922672847212838099809362410050545500670663248386481977403202,898207368608151029684859385823450709752635955720571148600885696706423057119352587471524736385876258006853,19489287279121817907796597364656468916083015339718654646351318904139723432478059374407,36997412994932236667391087615387464,42269215117471162128214846781695817,10147009080681900193294638588367870267146668343164283956040108037071088798476511110975621115200084788725786442,571203541823825920907524053049293765621798912786336779492661698553647225354284898491232992364120034617163,70000534789107595111427735054523939906687165193079397933827005401827838356253347107348474263903512396,69726994851541250110766919750958180428308316906584568796694324614746849937889794527029619690253166413,8544987156873485731375455166129048296252850958851931913523214289388939471041177977164899693995854,8544987156873485731375455166236894663935297461390349137061315854818240243980969136599813347977039,70000534789107595111427728721812641109996426922260489486122435626025128517717766479467322696966186832,1039013189845401795368341558686205524479371963738057273149423529361340858406936507965000230737,15482503024420168926840148133289804631039823817440851141296035737494505418564491650898,8511596051213531507657454048757418695005133677691520497776220906632543337736936314901032228464467,69726994851541250110766918845449019282884329039900083496806077993485940313487501216313400418975721300,8511596051213531507661977398126100984872288041824445597005303603919689107088100498777673501353813,1039013189845401795368341450839837842032869425320833735047858100060567918615777073051346249558,8544987156873485731375455166236899604064629088393754256411259113591412156980979567045395932620631,26694136973138362909997292354873179,26692918825630383984315643852269520,1340496505092867894787381523222039429786465983441747972935138221009710380844563876570583902194,163634827281844225438303719281775277275730450079471526380453497305601104461112529339394041,1340496505092867894787381523222039429786465983441747972935137004025520080487206270938734766078,319041413165087936016941783261982959615]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21987152532340454338105242679209339462733435928260407257067772069796385381079238987038093566990805699637681779404707312605712950657519696757500675286524013001070186903201795319624944965298361527187591181527068121868356152480879241761435000327059810992389515682541574741125260515722559441847305766769848268839528024543218460345033984672918720387441738311466895487767471083606755220753234254245193236718601473027781451617079202021532048275267070723035231177032614767363250634630338286289117427284775334428787550149779358589340316632757311082334484959942490714872523528095732754997267520835148583848081804795700306897062798261688459149385919686002544751718381702756981949685134995818409893719754211643137946095693636518316158041365042440698083322824940379416522371917623858156393851954639795059613762980505136369235466222751304042178135651919312840596010962245165457852246702017067417834204010334250019215653135653143556298148715294747759897237978263132937787529200100633728367471329819238603524381058090140871610030351317158530252425421020680298290618526253320011398583037880931311673493347577114106356105376458995313226395876850236325991916551804359813675700009731254527531753513733884057816657987798504330265216253180440663289134588988733035619547478205816897659080733491539482030722461925004185452150232704054219609062757737736572036610280238818681908687174554873580835149185006917302897479639328761866864775131758618318640930807298860318142057421191939234101478933296995106998654794454682024174920741126553196273047903070775189741696887149146743252832831323793743824461138305900785292724655430567899272879398388679827678293436167927786852295554033311097166860700090738617294026086230157055745458952736143742432735970897381777565744344552441863229862974811243752818946284448810296610982618611738702184465054184217140749982129435744111093008206472840561830353612747221683238850288226932268387749598460659340549691392590271186220837253931786488824957981741083737780230926956885628544898686878117116061404886669635404613076055821484145768083471949589228512779967064398385435046748694558262657400192948821928546247355072354645600562190137854484402612998073610425113594400054445375139423269668404380607854669023528956176496337930830236105520449303261230239082088096254877138319608976634762322036009923729768884088544069920426385616684921031203809782137201285548351600390214553453675437644112581486379606092804239318491145624467154907736904823585719832448096488527384267423443231236534921287413986928639029962428007784281278404480342632025307538301700291115958117163489058577839767577412764873191808238040869546837024203777199307178947789339985888491239530026494679398619957592520859138811648463476973812107131226801939678089540894727584119494015606827903807019689241935249809196447945232421607655857641328543191543751209594387919357787234097941118317485001133778427813788358293270677133744325758642815812)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19974954502178250175526462841362348642743617049481689526664272006574449503779361499210,571203541823825932345594203000910894498132195971611508103793710423595129533590026888058220076044338669643,3032763288989582612308928919636215999604812,8511596053700269343654349242147355308585108959185312097451260527929196789418558044600496216942669,200727545039799748618193128810036537422,571203541823825915933259401521490816775004975106701777099414855708994292648280512678278235964558310221988,29856905399157844589162622336018779,8762793323500874074377705727568221,1039013189845401812556229696980922129757339802375710229255243795129992768055180744218611132835,1039013189845401786321753195326825657042741643063466809027045241090138299310924066263050332600,1039013189845401795368341450816799371571021715148598907285480446323971543448195618044005951938,281811183622982011441178789212788632003,1039013189845401786320980132336118446021949463739354064627294032792394159665314660790959188431,1039013189845401786320979957093169681201401115131248775631571766130589818650097058040386791935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25389828101234015209445819657056364883840887325717264395518371201256967174704864392023700142545309184826474839155239285799037692556719800536897245445728661573918018351814337288530202620810317240909394681825096767591535235345938118209891165916519352144698692754285722314961674235485392650153092456144523769939991343327351018619730574808442265173732452608998161438623386931309682982686912259289525931702010699176977366228237107805393802540141582743188795195008207387764742470145083560065928025807880598145181212531258424200442270529438570193797697491327550941389118234306007141667805419607187605743485376995215831122021306022099193245402730141577404998562187998650556361198274413314721917065478808884253939187115880454029546982806615999946380031489088653832693527549519891093763659323291904754981561095824139086182506858823638107507096237669463994977876427530506112511966197898600190931606322675974578971343714730201543145308462927773255354834516908625996077836789002465474854853851968572926231819997166870805750014786545009170833229718277549268193034254548162233692500544278992406858081023282147747023899179870930940806311242341777168915981777400735989031085462861518910118296106317971934591697543743464696333512153212082713280215625250105131694292967353843618827539184167352283241207532151140527003968510400338593771555792987527342341917744190719820850610119682731323583760591987233374507992285736405861683753578196476440966058896865941241051597982061612379518579328787827115629381216824157959135768368037940228890136024647357880932370980761969199492602214977414634039917926302270394784621602250258808423223711610341975699661425580990469621083745628084608878481412933629005311847675297036495163308791182673559368749585382874057957698666253653164056456592239750539800657550643150966415142856240491354709267116904562614710776604611322522369400425610441020546610540687048482034718358317750168901657251506141672266359899407965362893233079009667229505322987330231141394059386258763233455761167290631751259372849858641942005378330753235294556519364171173488372572370485032182018918433353721883342533951422931249467029637565210279230388718767548785637710294447876997093074781226362409726146916903168318027177149855247527032364436484893757551884313948184499688461478165678425886407742819892685142215518464764836969180915063061431452550236347385975266804251163950477436206963338877119245566523699630640205128524447429454343878592763707217981997826269154146619787483704312029816812058474069746328307591576794096328708048186074235843221747170777694878707943380922275698331223719449189829520143370718471260127314221309232035987026396569543420816167521867315706686703907781643096037613820830772663567357877956257003162328713496975752885518394367963311810472363301382026184131381203640660909808567158504083299502803244698625671608408949952442559657676)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126832664776050022744260248668599814599780409561920016556588350342020946209176786758117901,1069676919372557115727129193015,1077386947982375366529151270718678580302223049979068220383585461206582567215059310290539136543458448648773,33103121022758153324481315750029896,29938936276057447385418350557276760,126832664776050022744260248668599814599780409561920016556588350356528056044552336854592120,106067228877151385419309299435674035805658289848732960367651450,15482503024420168792023956136303688305637257026601564521067913859076871016589899704971,571203541823825934336769287004143604041653632613260883850700843606340086292478059153735752905598823836302,24130642357928786941123494534480147518530693797,2009193922394261207295017991806457228110621,14185327923602138917713378744480966342545772557526958548061066322783284278441102547394357226973984,183527756738235691124128073522313193685373956901247909300052275353584270215477261527788509,609280296867214286521127872018904135008552243431869464809031060989784646497316165687793511354980097960927,285804709201802601688288722337874258913,63885037550862884580570536261090916024982866234441963429732649373227920217972485259546711093598397427707296689126,38332820804573446453551460094754864728154007640637277860594364484897311934008956573163768708889688766042679127024,571203541823825928366947529201941978518566334908992948736837991745647972206305934967596138304690278476786,200727545039833596032168967220389948403,3722385135804294200671100763022225184219778354065480040349931949699513112713784925231102554917046446730092646238576028668,249924802143903106138642955375967513599]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 664578533572187518323889996050791159321222641841159064867659449616756405790074291179791612619676370563215749957189861271284749307716707346908793778305588338787601044195635464639741961040022970598334931218693951472422194531725505128453983212904603692668145903125353707938183063792774704477504507786182088745192502283250628784646983448677455947304916485382810115992729935254281825295056036229028607967168678201327857718250249217402596682210511895550994714948232933088173565154305815056540262277298467568838653705411085371294857060896823183591687809486783770674804522752924698362809127825675985043875407861542216762429935333162349412153295620603533437176407185484124050691339581395521082864721001297542302772281251383521245369326669658408828591185170497653001385175522012526234085793794096657565650465099673332417612446466580318808327987368228063443690316547068710577346192156526401614208516513164797937301207932236843730631834965671333167356562496169096764078089005559832539169268718863415947458600082445903451164088865970124667554505128927728007931569791129799039312800753184367983518788361889662638375374320627353147721135809820357808297149874016445914546900101571876467722788686251010924291144577330284384743646698065963131420788986008415847615371637011294511612153870592811147525963031833578598358794181548577159859787267554356577335648061433491877061385710748229328316123707061807718093300834694472524523780142067987216150413539048533583278820584538802060366615977126411321676147281831329594057889289868931615337274966580378217984119536257618196060429958659890628498852259683582643391686190168837210463698083600294842163853218340216422856561194562377761066415088200850104418943233697590651115445264314935483305333756478423180700474857322222629525976476232811634807141819678884695491820710204854268015288539486412115724047809683634616185464857982200440197825997572129625270495457324531433893976891805112643642072138490149861506883404206551053692725122115909308893678356612201068615631719112736287595430023935579682279837564386395422979362594071878774153058140952721885084390880717210720666829411005886115833958039654232769193771557732005254490472202151905934146240771001109057760909460521080722524325739968582669142551304981933953882473100988196773953385872422196116039614537806928649998718150425251212429235291127839551078201030452060517263179060868118545141209792522800845967518902388852220216155097964433547639360788701262345032829581896201064984116510242640070567629370981523996299552379463764148350382226223750218651344842442832709982206139830845040160234859071216923984718766686510370845743923815462003409161270867178575081292320528901207655533733753555868838601621447331269058517498219724150073146752721200861055422085512635400398001213577595156104545858431464025645218308440594651589572218788125159996001742)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1503459383199626781688857178294789682670583454935022872986028239894638794438446056031586987086,183527756738235691124128073522313193685373956901247909300052275377763524711724372073753869,22403290617460411514175790224891747276046625598296863928229037518748079860285872123151,45191347976164323072545285265435920,7504898675061337811918974374033410137618065197886743397812116352271385954001166404461265556638164131294326035,523368022165282601789496977220815499827932666553913145762101623197747459261136634040285246542351800225331364405292309,69726994851541249503571704287291359469605099500329806774830915003538774446919632209296766697562287383,7339766774710052663082994905321242585556511721267519823652644191218019054515054738804972897968289245386878296,15482503024420168792023956136303688305637257026601564521067906605521953328814851468689,895967623865973225473998268129652813917440526906921910823424746600006095631104723359660676521826726292883,109644454175799686240612635344035356753137649385212973221698274915508924001575868865698796339624226217,1039013189845401786320979957093169681201401115131248802868783195785627832375830897337550613964,895967623865973225472480506180030172040986256275774202043082341676090503344749512135538323591331684920820,314022468031065664324183173317024861192650336191503852028029595935132798619529474619039814940184543409491692465794559]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26911439447050763687836577315310703791375668307196295759831083940316630520679406588778759126745555822380643467019103040701767279658481048901140099139875367853661971502467015385910602389880221037903448552961747000588721501518998267763486048558367488772362901141230646244640923334189079314248775946627419619277287155907576093123901815181277145854919398894918079307975366528964955928511805626663445159628299776184549478535156939681914040193941144820774931113348247113425070349816792511078664689345881898352949123616024416033395036910970382735202230191820965415258452130887183309813125298723964731745958745352491305253514717197520923879931340126209810273893769742599590930567298562429165896383084555244556359772965967884707018926654903255814962157727208030320071858317227042075793227260434110256574431378377408904589691286982665168771217642246963031006766634869926180265092853150468739015316309676346320633152415784374553801218558931024106263847059191069171245361017302917122422252507247545071818580051610519007248129966343385852239644902878433680539449066936348272768554225610080009257016219546722818697222676824029007760153259768354148054236237033421145897611253456114173089707844227253014506525526327403193781724070850482212378993530770655855534348687039082835073128915933695872198095687243738730332545163211326734948374401338598772700845246057459452723980796741618376962351606212945379787315301264491014909205614372896169117011038889509056934185211510630602653896608420548073214092765800315708354838231621842006106978858877177810778917854941390851591918846432844732451609034394038067980735820231690591002114299282372364080918638867987773953306272643819774433537139712602475311912532694484103743153624207692888739321728192516197647687129327455464531890230319940969751653994104369293975504983629132366047817872535258911213450338982231408693097327469049777519110581589113262520455052829182267313040834549925245316402142529829931538429081793947152274269358812491083084926869644231600423529507552990537838122339480122717918417618845242438323862749369235742853050497183366467867216416130894597454962166714412852474759589893668905900153807233473107944527695392726465527697242094701145845638466063693605143363993952862762527489365989041541319374241772332007288505448350601698589970928028005449332393107064385517083808829142639726333697732054241845725901145856421458761107633153061717597384109027852948008396271662209050587034135600564219669254241701450191447086908807570158768621804722852624393824480231562422969599063475651847308868727551400455875726032260433821951572938453264324223488885577825655365837886826717292232575632741372033498029779244611368266141823412303321349018011780743950305982596794495789119809317660090209519229547504444792172948146628234941288833908959013193790605417106008969847737481734996968345272)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [17201464199093058415306137727839793,978838179326551981264623632507970933404675617378232562971900326322258955623326698820463026594231332482612,1039013189845401786320979957093172493490104127329170518672487611899165301332166326650289630784,571203541823825915933259401521490816775004975106701777099414855708995622849861675176626670875707139272257,571203541823825915933259401521490816734561763694930462589137880689552585947783530966044146450364496981570,4714342874379803979978128141891,571203541823825915933259401521490816775004975106701777099414855708995622849940906966656407935324665261636,69726994851541249503571704287291359464668184044791316234917715345510915312121041785737560790495505989,69726994851541249503571704287291359469605099500329806774830915003538774456823152523579808896755281478,69726994851541249503571704287291359469605099500329806774830915003539504673090113070603004017748586055,8511596051213531433541467808507246028401877935155189969973830590499602294905386306899497355161160,1039013189845401786320979957093169681201401115131248775631571117063776776557072823647465483849,1158017758700776318107701230758172983148355390254358603857800293447523029984176033435983504137861694860874,1191613929833443381266062864966699647320180072712878346881300129961979908051878447616696666536935801597515,69726994851541249503571704287291359469605099500329806774830915003539504702797046497889316807320383052,145734091134719382992751502349520030712683315211195433766836940469360040003218485523389287652447596109,6092271509561543461769073757446634788658816218913226143784873573326820981716185236203247788609883650004201038,571203541823825915933259401521490816734561763694930471577009091397604104806111917700246172432977902022223,1039013189845401786320979957093169681201401115131248775631571116994441254024714996590542171728,1191613929833443381266062864966699647320180072712878346881300352958542191217492788954339465105870235479633,145460684794121506502204939571130328042014169032333782578283707272743261140736894236826595852432813650,69726994851541249503571704287291359469605099500329806774830915003539017816021788853090192273480724051,69726994851541249503571704287291359469605099500329806774830915003539342334575447279816975429501300308,69726994851541249503571704287291359469605099500329806774830915003539504742424426677141216445497192021,453161404079341084386561001689904985878717204337826395716453517840069938742814691582145352468667860292296559082712662,69726994851541249503571704287291359469605099500329806774830915003539504702800674013452130615327567447,8511596051213531433541467808507246028401877935155189969973830590986459353555540661411824929975896,8511596051213531433541467808507246028401877935155189969973830590824091131956322498978663085747801,1039013189845401786320979957093169681201401115131248775631571117004342355749344931394927832666,69726994851541249503571704287291359469605099500329806774830915003539261313884221267587428619137429083,8511596051213531433541467808507246028401877935155189969973830589850535470981780224436333856271964,143546840409936371068379000122402409347330145780302222792537385988317898925523691031862575974066531933,80118163882995619851669287378695128730609972638328796300210944836439894583463280062427539745601860361677195816542,4679299414620781903325261017264052770689529968188870349530220075478345871433681770960460642888108108876459615,8511596051213531433541467808507246028401877935155189969973830590256213379661566261812130339728992,42724575324255068993270961610554859791736580292863648139956301517778778998046446537704306090776900433842729016229718416010849,4679299414620781903325261017264052770689529968188870349533215057753274941213477547719706256637812963184586338,175401428183083481921464366653289968014589962923619,8511596051213531433541467808507246028401877935155189969973830590256183663054813632915278881992292,17756431249282410461694938912491495122316182743204807398976763778631978065709331449506991620337253,141359589685153359144006497895284787981976976349409008894119328987534502579447343292947688204223491686,655114873023069501047716877451229735379730204817185736738110036114890700254965179636710531681754776723510502631779943,1039013189845401786320979957093169681201401115131248775631571116994438835435061889195734838888,571203541823825915933259401521490816775004975106701777099415747804139772041082645305708076321305746583145,69726994851541249503571704287291359469605099500329806774830915003539504623568883983624994607207657066,8825953877871619002606806845558521600714439867349123636780343774283532177504846310772996043360333891572870766,1039013189845401786320979957093169681201401115131248802868782952277846165529893041076242067225,24345959509686140585095252131715266182689032437349003449480849928486984145491080622064,8511596051213531433541467808507246028401877935155189969973830590256213379661566261812130339729393,69726994851541250110737276070714694263593998487092524065927649177742007673918197844825925921657696242,135784726042896173477346193892215379152055568991493367712387961727570037189840176012177399,106067228877151385419309278831504256482633162117932760737067000,84776730019711453048571793124480709158436852740094,492563410275746762870765496105622073713090093816684771686832525651298641884911620889963608876643831133334355409219583]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2671324751895342179152027039045827623138907427483479949496467360512629027935451109606968400901563618094001836037050262923894341122700629843873706333452519652039607096292987402662566070937084183704633411703398198987189313004725117894707550774407227984765264709752966955917854778474125458104415981394733112661064584113009435701056837060830840952277713416689584646745999863021360956231275068648098775698184426337176950601177513370563739106104127903077301078146455125197136065707519550610839732546203299576817781979857912912209224058665494226464318720823733799965127425263605647957446499743958930868253729074176077010776196287475536035007715061282296962828040895065107234323909399144572814962252892576475462984075884420530433958026541814606396466938001374990898122379987520179458481610715650520447102748267692328834819766121649386725270335223419768374329099637656293880792981186082317596472674104202247715061662393579323865495557674500492799755471403280728903787894107105497287963196284035581282791034872624076300548403783566853286663146962230430893428745008303688976070991330840447199126407310992680651075014997055152289876285535778419474997935534807701595534828056232725768760239272304594393427236105007303595609842322295894363974350104190502363935593203639456547693032745594838310394305025289808693608401343561045399927115380311789506066809375074635850636781786143843851475218895319886922402299762305755182501244356467989661973594894135948662045843608598338696807998467929138520415835077101897755294485488098578686946253206485470839274533433844563079556952847240528326499331245218452630167088354117170333217119979573305887378559114017593681093727348126063002325975405039998792736125798594490337764834786019475626884148451065553664472116489828243954405561163172652285897088217082186910010837254582049815348887265160741378501498069579299911182407626437272063414106718912971727285513180852002371102464665892654430442599297198464364838522120653599796517862225091020819915827406828524163126699207624183342063403724288339602341498400503570193314736402548534806758496579446416791043945107084968622849512907011852895257028392934947214267823233322072995051621756351450092647673735275945433007254473955502532288259883212970796517636273676791871056314951670416358296887769511377855593012773496351183984991945872094882556335580794170084939617029943798979414838707046993775965373637491041530669512381250581396624840196261332962549367042856015403550432140383432126882121411900878992432933102128921129901929597877471201375970856161419269655572216582739621281727401915615952672168003432234120560952904202605384739564595356670392395760398334795400419839531005456694862818829659136027447087003035551779690324101034033797483510243058583128273662005920275593496463475604597863191702851412352317664906292057498687678784406279980163963868692575269900701309241602238301403980459874769121050874856744992768181050214787736252639270562036046794254849755145032877125267850398169027139177765094040658968739684756419187443633421813752)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4679299415987880527037947116617006671051033104536547236027950077936249070459974661271770407795770837499490307,135784726042896173477211377700218393035730166424702528425767733571840958502274057476616517,1112348475743405453125315606120189075748701523351163112863889273687922227083866703838725648766,9112358713289977472002585445336588908734377260384066944568333445924235288299403685833737332961766,1112348475743405453125315606120189075748701523351163112863889273499755341112488902054327202291,135784726042896173477602313385553310230104905634820054203787514599584172628410660309545464,3680424395351109663145591156711068797130124936674841247622896486363647]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 36134737328105501958796444001980886685205324229109980990763437217345798678350342791258282506789660396918120294335122093785339638830153576586474426473696966870478998910106804095989100996398529225349159449410392844066026520947436867805771883586414082598891313394390250319902634046093394238427337809565605894038617889379032682311346466522254016181310877111765381238023253609900604372559852437191811971501727722346985223223898614718368054173210745419568808223556631903097820638946398908920825145861648583350831040710986287856318745653870426154511405857516681537225491443784788787269214071659879581466037284444072090324436502265688929375197810319380839000771765362269934158509130964906828554608523115768823776796695706885646127100968674743557616418311788256939205121228114345392780050821517052014879024789285147464822231829555715425170898166824867023139839128351140174893249235463219850056244373328366490567010784481892008986729352446687231524484570178827061520618325099877335701399711397122710067398361750716879614669684648605386422528718196083155484935701056340552639967687148263001037486804269240246285461210496022703240537557003298414220758474311875860240544354930143490157963335071764214931906008597012626572491926654138194963480171360067749721638805166865607071591009093609979578061986199018583892129401356929498338546002695812371406413281770812235317422742473377445451297157540138371746301901776147408192696232802154478014001035487794075252659240453654796047922065884968676407670013005618703838627426916003759384921029308359426492805534558337028044177666101632291844373192799317489722092002874311059887645192816422272909754856539521215946510377707496069424788735814452717197219885968915402962496963991205564514744079851155852970217794526388465798997323589311421429092255680676951371747544345313579419772081290568863577320414402160488587238245533395883212754980464024124037610794156130419339778859515706868395021780865978995915679767311889998360997257024990616472096378103676524931738239927300588603851924263990282562466319452199239007490386558960492510663298424166515069225196958863320743408238751154720124754503456695988829133354744491331124204757973224157008998348942551248425795713026410233522083740300075068056216507635216918296249348973737197701337031148889439792220861153176834457931209106819055661071589143481394239025973452023604572376670436887312182977129997695315943215935712177352849340190504419657974000922119307384682780637336873054468017159601360490662359320679638194037197229203867019125231947449791512608070247613204215561022201386277867366824322810686610639438002725503541605690627130340988174439199713409651911885694378108127041199337815835535855960346136847697475797626556668482591200423385811501051285490126066024974557534942975576823726452408268406828138809033137400432963347715629492677762208157513355933025)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [281815159173344405303521543446601151086,571203541823825915933259401521492252378685027544695523220634865830615278510548322939439378887206823375535,571203541823825928366947551437641062664831083808289144943665477563728394606754478805974140714706345767600,69726994851541251021355899559789946639437359023312718205153226772153708571778051119603469134799680177,571203541823825928366947551437641062664831084210121735723028463336153851901782749224276488464224305132210,571203541823825915933259401521492252378685027544695523220634865830615278510548322939439378891605943628467,69726994851541251021355899560783865516535086666196291951234979348174365161960742081662208584085254836,291111202716540206030152490410398566086082757811915385816267577684474535340069071316802525742043170693324026117027020568432587445,69726994851541249503571704287291534714194949651452090236893899075820908380041752913574564647812575926,1039013189845401786320979957093172292622848594955386075927226069055749026113502220481045050039,69726994851541250960647496678729832050301902249600826695639317763929872163676232842620231355985932984,571203541823825915933259401521492252378685027544695523220634821229124881449302039868002959704466712015545,571203541823825928368404604981667331704553328127634502511631360039504640301415671005664561310749700502202,676029001627697357431815431488224745281408513670408395136837205131813876961470831993044629805843623485332516665143995,571203541823825915933259401521492252378685027544695523220634865830615278510548322939439378887206554940092,69726994851541251021355902275102668782328013282782209816842387342804382527182359685246253949106893501,571203541823825915933259401521492252378685027544695523220634865830615278510548316894515132913280717271742,69726994851541249503571704287291534714194949651452090236893899075820908380041752175542650120733569727,571203541823825928368040354564375007503755929020227692359905179865851031903352980913528015887048412082880,69726994851541249503571704287291359464668184044791316234025527633257536312388544194833185102962471617,30411147036409546041710245690111603876722137581137164761788803316690086864632853362990610180667923096814147936897689823851223,4679299414620781903325261017264052770689529968188870349533215058511505725804946276454194671383437344183005953,126832664776050025284237733640347347323907456066096746659327800915202070477365611096814339,3349169333111990642881180185469334278449691090895547882374356528270282353604500568713242573075214765089312213404211065606,4679299414620781903325261017264052770689529968188870374115999974293433090035744965637868791005965774242296583,1039013189845401786320979957093169681201401115131248775631571116974631794806495804797348852488,1039013189845401786320979957093169681201401115131248775644864370606984172587020654867936031498,126832664776050022744260248668599814599780409561920016556750649226886787606664015666852619,38620193936155560154156672540390156,63885037550862884580599059737991903636173761934487354747055007797515129229753749721573492771349709428624902435600,523346227616693388223811461152350324626222297175913104277916700849825708045196499735794190816211979613247985764381462,951961242420418330737934503006845700727410901129542504959651091515412127561870367367927730838340982911769,571203541823825928367554687344032893971888696181480509884534424427490443510385522021093444779139066344219,1039013189845401786320980037976305111313487214567865729943876671925554441690550954231647548188,743855643599255671371202943767428926098377353437255827500830438174,4679299415987880527037947481000825496875426918573899253921597105304865013330741239556225824360795532370752287,1039013189845401786320979957093169681201401115131248775631571117063763477634953108199491875617,69726994851541250535688677409418939316234886522313723135480307587677171409284388026726219547561538404,69726994851541250535688677409418939316237497943761202959617607882001922018189936504692601946185511935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1379053959011005272707705417109029305951886912307560428212289966536088403425418531361698170668459757545312352065769914953625572329916459150012757698680763275403936415377785836702045008538612498972598463486434186605465111542305349685098172239466805530037836682004050190023914203152850106502518107439104492289329604899686379579691692513431231688891398122972722053162813697828271609617383544979216376928507936794949583082728814713376301362485441633147639383281107928591371155282218423062849527040985414850573965861041945357051813303466636908102049835453525196604782520984485952271690625421982143243646448558111696269396281846288330082092335708480574220108328202619204148382915259607863334910570643832394342982293188443959576253072166633215425349361268155957415773896657005090398741925769624915735322523722557557598012696445861723249840583002523639608868819569071633533132142650539514601779016234444108339334828845494371696816846835086895745774458356745745240893121697055493572482156563108655484585118416304023512639804326322580788376081828347745363955020566348530926976894035343688859173179168646117197837593459235949951136491710132605527769210121797818428859007245857493808804344784740645934035619497453004844803637904959212405952637455496247947204706952466051875533565016574821794837509720623338238500693883516733390394718533304986255371268924760480756052968059815194726163842310198596273386338742673799649237682226410843261587081024518349914967623732689064390161037774548509150561230629225887093888506271883125653418639399730494819249748773766961310173275799285477324009218264152532882644763041442878610331875026200791558407256552916199209281581303902531933498990599158535288848649364590045337420842130124001880947101091698010008351871776715820481532933166365210422118740817708531836484007782179169447134196850399503785963327722035736878168393788253528720059634577680210764120594084014002930066751084818319352634386985231279738786647007892260636195178399443571252815886495075841884628864859699956250736944547455908129119896365821526751422426900632528755641662138267333997608980454810906290203951912803883928638617796041951049080582836754547285275210524558410507368655708905929247870003007215005743644787429799604444205584944057507627235793388593976643551917235725520691696266807916482899364602604784431749602990247763602358441805459528342435347000489949557558161599541200217228896939145428142182019829544561106605402767254764514571993359464536647763608960832063758345885396310344020687326866180820195909971298893050898313528745475348727914259344662372675162981450804846666965576858295564582010562811768789788391053320176563566920296421966177861958846152628222836019539663100600475318619242950277285324613191118889445447923507768925503502320157950922542728166406049585339128465439589235982202384633280861068929131502366741174642558878995217550977701429931513090492259927812710309931464192628770947951614131437240687131225267511087251967713012)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [29856945022911246129964012197557322,30830530399284352993549892046992460,741425236655704734944016966572442347417729327768713790366402320668257741944666097595140290389342771328129,126832664776050024621670084348453223730170893287502303224021329677280017800647940545557638,69726994851541250596471196275946348894206312987039188631922665286039630152310786975620701761889744011,4337894957014027327748425161964959223389282695071862581263876393138585863851342627183674862799475619211245466465505227924,5659072544369420592221826832528560789030370290338530081191087432082690362773389586561659788427715902346385855874936714390,37484418632985982056254483483538583,8511596051213531433541469354525423861273266446452666300519990026828835426306401514914430087967896,126832664776050022744354638101419147588225298225520850711309233506122547545427112762651803,15083317760603853649717046347087738820504741689775497388592775048032202978836344419429488511813636910880132365651643380840781344969700509,8511596051213531626228552544103004568458787242405937811974161029829058288834436489630686239634601,571203541823825928366947551437642277439591279235928416852231409062213018756032066102297811534223440458922,8511596058176542736619104151737418749144809741726831268085280150574516392213719194404728669844659,69726994851541249503571704287291359469605099500329806774830915003538368778914472294820575331242587318,15253321441562897515762067914893501518809223258502598628275191664068393558926823879568247447172281,1861977715034496332873318461641228198301199501517427568626717593650843835759971374614744478908,26936277996459205673998927826138301,69726994851541249503571704287291534714194949651452090236893904520338779115057168327568283555298653375,976598434584374177054369761894540032882099171148308206628650682748556949426670416258868711209500995073216,126832664776050027161512739967380697506161050605447669726029441345547213481572199970223299,150882063729369738921888591039685735622,126832664776050022744260270060561333742913752897870369217198978601471437209219483480208586,7798466497908066965405157991556297540355555704861117678281924985995733657000928636189048879339801402541192456,1039013189845401807128475513981725469277449880093464548633213263838959645877059114054946239874,2107453726481108076556416706875521688798985084806824790757229043132414979976132993016078654360557440636694160243034429168772387550599,1039013189845401786320980145816091779744406892658946525886264499433330145022775661872141153672,38332820815772717277392997054548415420717380769636161709453541468077009510589668357302592015558686757028465063320,410065459802034622748130801580372908279411239510754813423385071950136307313040175687424770085497864038061444866094492,1039013189845401807128475513981725469620746840910383240252236813225670499779587569433066976688,98208087369205611786465983797669601344513052785997578159174267538815995007473136386798267181760813858280941587350239356563374067765878930768890528118271]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2903425703632824937775692031053275762811647450425392574869752971717500011282298369391474531093815347791806416885931130656631192947325964887745162898314189659726161839299113483635814660712850999587541010977964608940555605975250229109017964631884047501396214684730500077217608960408111382541619042494722031382372653718225873317863370826788805682741905721081982098671363347405451641315533793984543485937617613700839522271487177421308243886028911623680931902914885062271105945048268435888924887808482925164977211093571656253859744086619497998731760118964244268851449955249020852059267778047452374264295800599429131811574568652630606836583304655154610539648147969549755947885573703415234577688787387380764108982854378107518554408157715161625847830348595786481522917498775366547657776076195061699896233778208770023849659662619875788390193251293285632205344366797650884558354253460857482170193302127781094318018165173722043949939768654529265994447173591938199391337940066670889288900497244132389152238604196240250515619196991065488541333769428913995418934549025984186377172706776840204322315175501780392010432548831661028359178388374588491887339744229521482222204272928221322733545614743610289824760270086927240291220147672238369146770027181551689926416522581287079159351314418624491967449842708990966342682894339091355208410192470148186255710878215729056469254128832654076872618993581852890894594301218035458371278474121256555649595978789424374272849544451403622544277918309925018034714071503172720627735487551467799242892280449919039906751611991729373037933154128935838167257532750879421454506948261330007005372654238587279225135768704811996932841277497364288607716334196383647839386349933480110853762880667995310963219623486132242950836636568322799409218758900095889703522995692889877544770417863162544316986516655610142799448637321595903036913295963378493736479517856879146060867012690656677931221621602603596741182039472257602618876915891499014477191115373983204007001424091755626037335315802909581416508765998758623656821522646239311670573974529660418299162410257682485136571603180215355689787553481350833167754017258586364424162071884570510490727717092928805388532759769483534600955441348926732579521010650392355229435057977300774169543598887483491610129944085193221579170580111044676434267666516871663810922702169296145223219259291609877306517608104465873626036105706654241390335800385133152954364009371803013356646032771470735189596066551947019977098271002764135845205630052964681838562055261757476539013171531986764751607422480243710581839020052405584510607683459116077936988155762197434036488982690988415501325291290587488343318923974119114104243123023810186154283343872226152654609825507822857284957639184437127174760090112417160019401794971241286440846602713226752189600403100071063234173358711854466637612687172592361158811421259749089537139756536287037864624657146485367411926504385787156512966308248931476166877140282)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69726994851541249503571704287291534714194949651452090236893899075822287613611407979774290908084811378,257257534970838388251515711288515831152219859167348136184201503964226214251277134977258502565011584419756718003958088457439524488,12282964469735078375557695790432017828646752404665884675971120816013598513098568603620251533424379,126832664776050022744260248668599814599780409561920016556588142359631127424031473407211376,126832664776050022744260248668599814599780409561920023869127218809797632468319448479151985,69726994851541251507023129854884453490646478360804878581919053456151339706004645009708051814140163957,1580432800146198529830725433074623290863464470886561657,4679299414620781903325261017264052770689529968188870349530217518519590019901644140267950872785055657373054843,126832664776050026498945090675486573912424487826853226290722970107625160804854529418966918,8367254154673771582428423298685006745622000742293641943779567357121425088989369138917943858077620796565600135,1039013189845401809842352605481323799517394841234587388944228610698318722760599776202418403209,8511596051213531433541468250246008374783207576463651461526320035966016218291123468981628972414858,1039013189845401817082671155889398304167498223980660833354379834777124000321557895720055453579,8511596054197835428535046906427428297601066550991516911279057652330726338792834536786636340049804,8511596054197714011729282798360495831231890081059851760851616893610648100517225855268811014518669,1075147203240197562319322395968937853660737428919776952194006552612671892269041848813074391215973903480720,7780118508980146393304811636630247483638633434151434007894710880453466515480758591501149285016753963140233105,676029001627697357431381485779305736936256466259377924669963722158224027226477591475868071422744854653335061322119061,1039013189845401809842352605481323799517394841234587388944228529519130064847269304508979722135,571203541823825928366947529201941426311455431375550812391133441919461230205567077434937796010948031526808,69726994851541250110737276070383356510826792063412647698537774261294099821186743923191442143898089373,1034831797881041902315717704696875360235074219099545627361313664000116636590661513310047001660261046269855,126832664776050022744260248668599814599780409561920016556750649232931416704737161540384672,529502791084855387860585306216654292967230799576717525536416899281149612875769874103858123660720368946354155700729764,571203541823825928367493978938435527283682730421309500575080142526834909262930602787611292178165344090021,93180765891338513237587528176884120964216797804455,571203541823825921404422226879241423202965479950095048122573576013593969182503956565308686804592676648872,18418250380649432011517205115320235,1034831797881041902315717563884646602956989331160422482907118347676616031810690939844552878000282345256876,751348862987041397653464590033461295030968032300447663,571203542257706451637329196335643295625098798554251138085782493372240191904286273384078897448166734542768,69726994851541249503571704287291534714194949651452090236893893631304416848879385075263882408012920767,8511596051213531433541469354525423858460830605908882293859199955772035618053921581652729158285311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 27302559825035649665919651561603161806052120298295125017484625996646018776519923133815821492688472350497425874913091618287337065636185683213245344880487046920172915262926466186270614991913131643971730377823066651739541469852784915307598123096659387929496523556315654106888150039263466411862677091988217567067546039410639310591051666785809706667223367682373757014418964061136297431343191002495213965977520305486984082390905171212147315717869506688979927485157935935736950091508620306743533156861530021015028615695014713788489159248672355905906047167342660195603420653402297956969045807470111132614859113233728069483350726952129018544012357583784195816189871511453330870846549900843335959156304717962573820603254471371789824488702222945519790115581629015406247475824936984613072347545447011881792959825303051131485712322744698159804701862819286079411023432687740981773068387035965890719499796510137734615535634858640997080565093519341849657378661547478921711544710611069183673247553434982525194866320532467174718113645441463923270475706747821432545994477778004692136463120709594661359152171726965319271265850746919852843167121638798955483276574921741436185521622477282083652931058235896426274357260099148515697389349237545385336325193808932193050035437790284983780548923998419205607476791407046249141663824756871538545822931790709567399400667298408628684032705477696703056802678907408301570584010248977259882793078700126431780763373040944885073156542578066538255299563194637892859915505641581888938503943274142757355555544475135294962997996576201047678509733603603570957915480784165637296853994141300570891955808138796183552141900023559206134095270113385255189643708616166379083650909552948611458056675215438194250009694695679603446790882939317635234929531593447181048570945102585085432742919687206423277535162732864624745715113171167516210084690541728290057199987362502379070453101625553383422342885403826116711496379587177981286557468796315975643326776868880981949649587807294062253573521524697129529167200068565635192988349205788924118131121819534123334014328559883957610634625743737982254362269393878669699337525278076898247779771050888746693865657931342608753566612163863290733961109668408309952822500198157725976712520258619118523014661533474889516542355041495470007106627179072918637625725553798175947208927721188935407053236139901661337674315680859194081253578530339812697731807424212832702395769451078521716580987124370131591547551003333417638560882996822397509533636950842547658409931222918506058789060938834710608610565184207686314129680799729840192811308365015682889842381986913192841832383796935831561775986498458309498300968063877377001405466026100532201402600954221165073400385015825571469200927977446333052234236893912158098474195874257715518788810819909467090842097599246970741300630703130076082575082115753547139117812035803616146666428138886102836815656514690952056089749841660580669971745702929216930083440541146627599028984268951441801328941730908)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1889953982473165135745111833044883826371735476880073794075668946339821513311631640]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 281 s20 14336 (Replay.Compact.unpack 281 14336 309221575350444075481241395839375100583205542977849512932436038485734672724241322902251233050289296701302029489143905825240625740210208686018095999891465722333291089704963981390332701053273717180372007654776777291211939485411265244399960473853928367087133381895753450742651157802297455192694890895477308237851923910012102810052219926499011286993674597489638103692065095783648950407120918130045127177933215659833374836145646725711424494011253995294709727663987964208860866256091005937565097853506081241988828747732351092504959961992314653958448878475389917615296030299489837634735992641144158455444235726999294036982803214108732868311317568071121275446479493984205725541440290126790265724715118058248110862860361640317930732234973667606273275339048889310739380547055239156990834035190432992113059199079576422235789673341952277599312339405135760959790711728924420756720733278741120571500500917217159201100604926613092534275171997064447995474739514946196641069895985780662266693321403348061496377822425567195079588314959996782719128289054056452308250203115472728076515537117031755503607925018936189223639444463883525733700431643546746574020760289475026562812461157884196945773301876767740227904369467792530431481398723551641769384909180078824414081268237964986962186603193054984339183836380285265966906169925180466725996750201876124119175965543469959405633056179850726943230918183258709047680723494360873405592116057896052877195715428053185848863902152295296514917752142426442242392823947637194561882591435417001753774914756602340616748)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490290755669541031953355894082456694090659049060911718596616 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14616
  rw [show get s21 14616 = 61514547676923695490290755669541031953355894082456694090659049060911718596616 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490290755669541031953355894082456694090659049060911718596616)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490290755669541031953355894082456694090659049060911718596616 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490290755669541031953355894082456694090659049060911718596616 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b125 b127
