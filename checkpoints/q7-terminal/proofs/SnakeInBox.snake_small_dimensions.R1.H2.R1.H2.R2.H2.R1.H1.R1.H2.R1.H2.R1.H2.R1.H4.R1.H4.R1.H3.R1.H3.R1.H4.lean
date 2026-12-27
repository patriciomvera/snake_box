import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (.fork (leaf 4276487) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446877058986332691415044) (leaf 44535120011273))) (.fork (.fork (leaf 31338833059849) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4260111) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 47832446984199) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945329673)) (.fork (leaf 48932092846101) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85214231765019) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 61026184060943) (leaf 34637770743847)) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 34637770711055)) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (.fork (leaf 61027123585039) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008639539)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (leaf 31339638579221))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 100609542250535) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 772530199529254877038446444568) (leaf 4325689)) (.fork (leaf 4374841) (.fork (leaf 34638576115739) (leaf 34638576050203))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 4211007)))) (.fork (.fork (.fork (leaf 4358463) (leaf 70922862583841)) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 44535523123271)))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 63227757764691))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124802288099427))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 55531981545509) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415221)) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4325749))) (.fork (.fork (leaf 926053502972490749277473914934) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 137997233135739) (leaf 68727732068411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 70926889558109) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841345) (.fork (leaf 70926889525313) (leaf 74225961426947)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 4407695)) (.fork (leaf 114908697059465) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 100615582834823) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954929177) (leaf 88520954912793)) (.fork (leaf 101715631349785) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 97318121824393)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 133602945179827))) (.fork (.fork (leaf 134702322573365) (leaf 134702591025205)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4571573) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 101717107875993)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136902151184553) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 105015911309487)) (.fork (leaf 140200551866551) (.fork (leaf 105015642808479) (leaf 140200551833775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 4587975)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 123709085573321) (leaf 132505178595529)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 123709890978005) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890896033) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 136905372803303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004750229731) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 140203907735787) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4489711)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775554793) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141303956250849) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 98416021889041) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422911560)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 1204259) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 11275624488) (leaf 11678277678)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13423108168))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 13087653934)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 131953073193006)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 131953475846196) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 131954818023496)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3121163) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3793035))) (.fork (.fork (leaf 4071563) (leaf 4136971)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (leaf 24764350480))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28925100048) (.fork (leaf 29461970960) (leaf 31609454608)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 34293809168))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 3022995) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 4071571)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 3022883))) (.fork (.fork (leaf 3023011) (leaf 3121187)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3596451)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322096168))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (.fork (leaf 22482845736) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 28925296680))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 24764596270) (leaf 28522692654)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 24764645428) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20201340992)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 24764743744) (leaf 27449098304)))) (.fork (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29462364224) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3481795)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 4071491)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19932971080))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 33354743880)))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 24764858446) (.fork (leaf 28522954830) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 28523003988) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))) (.fork (.fork (leaf 4276487) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446877058986332691415044) (leaf 44535120011273))) (.fork (.fork (leaf 31338833059849) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 4260111) (leaf 18143082831881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)) (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 47832446984199) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945329673)) (.fork (leaf 48932092846101) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85214231765019) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827831877675)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071037453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 61026184060943) (leaf 34637770743847)) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 34637770711055)) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (.fork (leaf 61027123585039) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98414008639539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)) (.fork (leaf 4210995) (leaf 31339638579221))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 100609542250535) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 772530199529254877038446444568) (leaf 4325689)) (.fork (leaf 4374841) (.fork (leaf 34638576115739) (leaf 34638576050203))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 787387293610796814962434359326) (leaf 4211007)))) (.fork (.fork (.fork (leaf 4358463) (leaf 70922862583841)) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 44535523123271)))) (.fork (.fork (.fork (leaf 48934106505287) (leaf 52232641437767)) (.fork (leaf 57729259987013) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) (.fork (.fork (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 4391243) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 63227757764691))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 851768033450251791294456725528)) (.fork (leaf 851768033450251791294591041560) (leaf 4276569))) (.fork (.fork (leaf 4325721) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4211039)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124802288099427))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 55531981545509) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 57731273269289)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281)))))) (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 65428660183123) (leaf 67627683438675))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415221)) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4325749))) (.fork (.fork (leaf 926053502972490749277473914934) (leaf 4358519)) (.fork (leaf 4301323) (.fork (leaf 137997233135739) (leaf 68727732068411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 70926889558109) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757))) (.fork (.fork (leaf 69827243663423) (leaf 4235779)) (.fork (leaf 70927023841345) (.fork (leaf 70926889525313) (leaf 74225961426947)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 4407695)) (.fork (leaf 114908697059465) (leaf 114909770817673))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 100615582834823) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954929177) (leaf 88520954912793)) (.fork (leaf 101715631349785) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 101717107876007) (.fork (leaf 105015642808487) (leaf 97318121824393))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 131403384938639) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4506031)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 133602945179827))) (.fork (.fork (leaf 134702322573365) (leaf 134702591025205)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 136905640845493) (leaf 4440501)) (.fork (leaf 4571573) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 101717107875993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 136902151184565) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136902151184553) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 105015911309487)) (.fork (leaf 140200551866551) (.fork (leaf 105015642808479) (leaf 140200551833775)))))) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 4587975)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4587977))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 123709085573321) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136905641107669)) (.fork (leaf 4440533) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 123709890978005) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890896033) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 136905372803303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004750229731) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 140203907735787) (leaf 132507192090831)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4489711)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310192311) (leaf 141304358969591)) (.fork (leaf 136905775554793) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 140204578857083) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141303956250849) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 98416021889041) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138000991215671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422911560)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 1204259) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 11275624488) (leaf 11678277678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13423108168))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 131953073193006)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 131953475846196) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3022987) (.fork (leaf 3121163) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3743883) (leaf 3793035))) (.fork (.fork (leaf 4071563) (leaf 4136971)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728))))) (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (leaf 24764350480))) (.fork (.fork (leaf 25569656848) (leaf 27448705040)) (.fork (leaf 28925100048) (.fork (leaf 29461970960) (leaf 31609454608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 34293809168))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 3022995) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 4071571)))))) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 3022883))) (.fork (.fork (leaf 3023011) (leaf 3121187)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3596451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322096168))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (.fork (leaf 22482845736) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 28925296680))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))))) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710))) (.fork (.fork (leaf 24764596270) (leaf 28522692654)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (.fork (leaf 24764645428) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20201340992)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 24764743744) (leaf 27449098304)))) (.fork (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29462364224) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))))) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3481795)) (.fork (leaf 3743939) (.fork (leaf 3793091) (leaf 4071491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19932971080))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 33354743880)))) (.fork (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322407502) (leaf 19933020238))) (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 24764858446) (.fork (leaf 28522954830) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 28523003988) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 31610241136)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,29856974738307892275596510602104838,1862084285640941804983915515914,19959713518988996835090832587165709,26611551472501694385986224773140500,2535586541190792238241093783573,2070030404437952947544372187164,43974660955555465882030788471492637,204715715923834479875035254791665913888,26611551468874179003327384360587297,180786690887054981592196098807461842978,2795589178279578608743152335584827031729545696354209435686,42512821916204311943080085215842343,30402882453412891824168,180786690887057399296261342489443831850,29856974738307891843248747082846258,329669314529127012267222960764056244275,22068687851214777970012097658523714,93547479454289463579724541379562873431461571629128,43567269502090665129625028923592778,17525824332698954829484502415052886,3169205089899514502266808701016,139864739929,271180037251692689122361962511932854362,145237708891,110339657821,281815159004971260743622292214492958816,3644650234838908665822849798241,319035490701483669729178003869753413730,271179793743935201530920368754601496675,24989711405599679413259709092335717,147387617382,42269670743487100654289191162679401,29856974738307892383682901658996842,2308629782568823610469485178274284269998187,2951377208353343733151826251884,129667010670,139865002095,129667797106,146311647347,146312695924,281811264772426257750606996552715341942,139864215671,142013272184,3644632100508856551023087980667,285803329829589708031888176537700601981,42918648374063510722972253082226815,3288099320137791868688260272256,3288099321908733349556975440001,3268289863133344097525284802692,28337441763843861024902,2314078288610224768659475242361886428565648,2206991148294064896001969964121238533673771585601999573137,162180745131974368052331511499049046167,3169281252668872079474821173402,20690524052786957896831858349183135,20690524044318278513075531044655266,26611640623527778859129845882032293,220668398984603230484223859161219600552,2228486730352105438275489796266,196739374274607258476056057037340283052,24015492156778941549673108508283054,19229546761166655046053559698624689,3624840776063483376198047174834,24015492156778941693797094019338419,947461101360763281642352238234189933482172,24016036828635119678110564402598078,169496772565011004988657949508204433626,111667078940856538002387589058337444064,25962128087993308903481781278216419,6253327169653024944669174971944397190839779549513811759346,35782670429528147947932117648534241273840218336080641383684126828780458249,763345603592946392469190116995640607338919519898210589,186099059659935641976475227023529480480,334986226650931676194581820187061522721,281815159004983351034998308820271501641,3437802975896124263591598594098926881986422924918541653919360930287953,329669314608361220000863099292069925202,329669314667782341296265542130132849037,1339506266191988751727519103063204220834209,3437802975896099713727006300971333639653762344940717400101161970471361,169496772555090559712900302500565553602,34401264525765547754731697400451524,169496772555105068446193306927804125638,165508114913033589042080036710906237388,230707052368206633818944598979028297198376582899867443831425705383012969222625,28162481978540848854851635617557165176043621129754356941772845045256557033,6253327169287560332355655120495123476939069908722843128306,4697656368543311684984280848560168912949586577591042009951894422438786958806653849632683321290231826998366719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1335851299031273385395213570010288110952178487876639513134405457636798963197343510331902588634240608291782917440891008330327840749358266967651373715335131876798850797170090091426435584494201556220973067526161114508474820412575495589475683469609823633858293317883300165787317020157799584134465699115995675649889224194317973928665111498353869908449846510969073508881196356637603113821284791758454059761420847869892560955146517425387282247096689948159079825057615974957410555472664777331075093999569329147958599165640404640293633628388164201094663906616505418831002387195221185664706953444095397569981641240785847086690940278637824065410950553744015710928314454498430121068534740184145399551047778891903215542214666461178404040593600383205584537262841133850066071225612163735454972402485713135820710389768867277906404264891147299577309092793095517174724019505872493801348598834300968242700088613930883984182289767192748274241770079704927203674508272170396114342977527222742559361181753899713217620887214295000111796253574379460705614993269084094927305453658840440441473179691921954790715966243087278467040285386156355061976431873056303075313708624952910313733793641932602147809310068421175420507520013894048426240230653990822516624494937178830894100022496182091133603379959319394675296237632484546080620176820437860106138352747310358793319701367031555757029116219053318655880389138318671813824400218624542546109566556727337817979518470228881772936116279444348869221205141734283703748181846825154198446236525555756174589945693885954137672953613002958482476523185423051810810994146340574255275661828760258637283078940653217514533420057509424823358538866080027409620366636550781616812102367745632838796720018956100672064261249141519212995718807669471672609901488331311142437883039875568790385193338492141453655223182771358909987684178332503692855086046184390231032453485841717987429335073081917424099429748084145736156626889436712614866775637581653282816243503856945666180668277831365742789668503322081413577107342034401055349445471135013678184162588272291699779050769637703995320083216912977163157229063604747018337693828484873760941156625571074997414350859563641989199366041224388817544499062360447839960456799416251909410318917888352619306018999065446967082010482710690703499811464315819500954498633726585883757092565482207282832727802097144580040373122546199372396907776653595813021690633818545304085652959020838383823210128216504248378893392952379511035508132875724415592929085687753984083077992375386040272795733587974367167973136006245374708223033591579739220248551770836774733221105223805062347538229652309490099426352432568444953278642199639889407419103515554665630896443245348364215105740923064723198403610688040663354181611758333236227901457419737378825875621539251961983848248663376446666720349103997179925396882765876334086214354183315869067330044722706028917543761489645217276852729772490882034146358665731899813973264156285016926986385992862979334413790760576733355198894006688136089803721017765702227912889287468347112667368095195900351216411054731600594207568764773376594079824020199914125425406103129240631225172188941994288555965393440767774970307175646870)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109646286007343011323707789903,43162096766047774152942870219264592,2308641084901010426155525582032168899842854,220668398865760987745790957904384791348,43242750948432238402841872903017270,180786690857339584946068513693184037687,230707052368206633818944598979028297122149344295165584021027208919074750960442,230707052368208281332468732612317685216448486436399238529350311133989180642302,334986226650931677965757552016664302591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2732439421179601354086027642357281389571816903686948922177156343077951563061729702525580356960007634557747333650356327744704956097297588845258184205381229659789010352217267436324097189379224774438708653151894428804396887089549649278067923414077493948098911847487744421777367949808919365308694715223320999652491536616392663562718074341919402333115662224759218841282521639845451504261794089191889771922461921220000580521439351891820783329829004205972807128724551885794341930474468131456663351827607662155764726420280285474529471236028821579969274632598939009691521194750320143327207642697541509087997793049050612519797747817009853233289605859811332924086156705723671445965889623555290832267087699746112422466207590120832931038248468705053670567104160921019104045286016711643848442161111072473324584219752930239682344791019243002133254149507262179153560562208284900967958997327386539459991792451946150255561546409280638229931016558990568729136541656153834708513852998610552211712516062179798744258046211040075334839089891411613391234804806728374210567427804606266617563088026418589665678380709819562348086899829635083331846835511461081622609951294205333644951132362343464938343166060654514298004470223135971490516606134521212150183084419096738619005892470915941988965452533237970687961776464145290323493599787231313047438753390266814155991972232814919014547227368487159152618557703387705284711892186351168309879816122662796091455134218092241494595805112000141821507305404486365180864216980102649795339854156376579679246471155396351060740340963752293422864313007004804760428966329525177204120654239179753626526433203085134416781485587648441169242137978381402015230685902376988432824341209998616177321551406246643258001547600067944234691477468768467427395449917285595162668333216202286854940124654594218639261465614396112365137574082679733439839094292166412090516929834583300153500609189873248855808327177837619826979674397540926141675914344376050240541334536442688532666863714903782813103243102269199033534335628687669289784444367663447093703070377909026679053757663748209515497037821454721555012871636377480313498177464776977462744814250003682615211882397535875960714130503760611012350727109483855795445800791446728283297946275132629755268301764215735845066500133000793469148496851598044232075570951599654642028499518583866796209319138581421755796853650069352061091534396054852161497568781920336921963323044061002262438661837560529712480309118239521466385192057906177090196762829995360404520658839102216850498091217713674916604915124905759850310295872154971020271385954252886819095535091121668415440711817320467889471644004150945350185686945234293281038467762025184773322423110982538608559702523236701380032013159103090072449640865977572998032138615650219942705938402861389731885153966737513453769191850260)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40242836255903469238386607994999812,285803329997958015855437189731939980294,4199373111202938668743448073223,14185327922608160237309224791948886319483073803198466263279935583844598442603289059631527184405516,204715715329584574506237204186199102478,2911758290802637286683556647958,4679294939232693221370652563541134937046763377160499156717522206376992205719510748056047808221037169010119704,4912455596463784758257670165530,285803329829589708179498160130666992667,180786691213871151963536491380830639134,40891863459700451058728490971698208,311059148824479106845913790120268010530,22068687848796335998934887491474470,41657524977320113908159717963498964063937754141739,42594189297145527381072347183256621,34401314102605517420796239815283760,4912455596463820795857493038134,29856974723800339286011030179058745,44542568424457712653901311507502143,41945152189828673927506035142104131,2733473160643470340087429076041,30830530399281991810323858977592398,291121134486348403863161126539186869327,4199313873395037688543783949394,2236792334558610117550570570565689294668317903954765407982117819738956719227783114102916879444,2911758290802529200292499756117,1644360053834124834132871930343378427253846,26936099741556029352577140663915618,1481004570367263352856031381048371540399203,42837340469862738669863241236419691,5268800961895575607762986800237,43486615319706200879726026239841393,2232718262605941167089381829828137013284872536016437497206688431817008538285131055990936015989,45434994447018386152554990564086905,138791064698,138792375419,138791195772,138790278270,138790802559,138791588992,138791982209,138792113282,138792244355,138792637572,138793161861,41944676733798531495709248820712582,41944914447302065171209562179835015,5120248157181329974775091893384,139867362441,139863954571,139865789580,139867100301,42269195287456958222492404841288846,5159862238438462143571863868559,145240331408,145236661393,145237972114,2204199758937258340170275439551139244091494409656110427971939572549286618431569726803982521491,2204199758937258361881623590190405719030151978505114389697782465526047200088444342104368452756,44218049870799285927118155486925973,140937827480,140938351769,140939400346,140939924635,140940448924,42593713841115384949275560861865117,142011307166,142013142175,142014452896,42918232394773811676058716882441377,42918707850803954107855503203832994,143086884003,143085048996,143086949541,143087015078,143087408295,43242988661935772078342186262140072,144158790825,144160101546,147384997035,147386045612,147385914541,148461098158,148458738863,148459787440,148458935473,148459656370,44867086978116139380684467528078516,149531956405,149534315702,2269384910179961916642213852219505820183798967102424349718138959905387401680871116702237168823,150607008952,150606615737,150606222522,2285681197990637783621013267087514370533553145402747877997385190523461870422103195051318416571,2285681197990637805332361417726780845472210714251751839723228083500222452078977810351704347836,42269848960903835281478738002482365,42594367514562262008261894023058622,41945350216704183943947613135672511,42594387324021037397513925176825024,42837994143311386508185462827783361,42270086674409139736314939791774914,43162037289307330768059620097660099,8762595218031459531729805416699076,8762595218031459531729811590747333,8762664557181212124314915003831494,42269611266746657269405941041075399,95713178291731974308605838146675283144,127614650230198544068040666104337929417,34401264526974030852492955592594634,40242836246231619887554211526120651,26936753373896771997326899487872204,2931508511770125558515583161549,2931578632419250345192301827278,2931520601028285667213412930767,3169281252668908119266956416208,3169281252668872081673844430033,3406956073380423186836915754194,3763492480381300689683561190612,3466384448821147227396076672213,3644650234838872628229737813206,3624840776211147409582806471895,3624840776211147409582807520472,4516285764802221305012859180250,4516285765982939033117443495131,4516285765982939033116906624220,4912455596463784758257938601181,3941850147122770305940413682910,3307908780684068547398021354719,3307889435804919377075756274912,3307908778618033211142551573729,2931567749578026538715247285474,2931509719957967308410813945059,3248480404358026903089242707172,3248480404358026903088705836261,2753243933792595895187973280998,3347527697054273456135469602023,3684254645279851767947855533288,5051104882929962842485103203561,3565412399737351657696087250154,4516285765982812925730270483691,4516285765982939033117445461228,4575714142308998702820923479277,3704068939906147500674023888111,3565412400770423373424914339056,3288099321908733349558586053873,3288099321908679299764377228530,4753999269073820613670764811507,4575714142308998702820921644276,4199315081582879438439014733045,4199373110022220940639400629494,4199373111202938668743985861879,4912455596463820795851050587384,4892629212726920901417802077433,3406956073380423191238183490810,3090043417567351111140193867003,2733473164185245202239662986492,2733473164185317266431576446205,3644650234838908665829292250368,3307908780684086572791647114497,3149471793893482829642153792770,2931567749577900431328611144963,2931567749578026538715785073924,2931567749578026538715784156421,2931567748397308810611199841542,3248480404358026903089244673287,3248461060364195340917863093512,3248480403177309174984658392329,3248480404357900795702069695754,4476666848432160529054062220556,281816538684205374286563181400411247885,24015492156778941549673108507727118,26936159182022499016046890506032399,34401432955729768767786889899152656,34400789156790314666822143133881618,25962722369331634563314672255538451,40242836246231324739633639013782804,2931530272877618485211369182486,34401264525766285732600836907078935,26936277996459205673996728802874648,26936278003712760627722096963097881,38944762048520955777487549300512026,25962752096817538851015082238055707,40891863459700451058748290502497564,244597423605431251003163463579737822493,40891863459698679883016460899718430,116933601584033242607104381085009596091044570010911,4549711394572603867728902718383357571207632161,354244615838900883189965544579389297955,2341300877963929563555027906908830953805092,34401264525766285750615235419706662,4679299420635888453825822705150584480948665789356149851040524583481352660176937785754482763563936027273958698,244588336937369961579110928389862036779,24015403025096113002293316307948845,285803330275256584802972368094839117102,18056804425214020374559704366217128456503796696445597978953101283465094351170693561953512302155057,81323718504469635183031472920533878957394744504889919933620948926728413371107313085134139256964218729726744827189,2232718262727535835834606875958377484567194292532511241029588101588499429719673807178087634232,372203474579307724337596985681841820986,3479275619725248328983523385117586881175983420,212690516020761455292052988652118086973,2874788520043643710325391624171279861749054,25962752094399687247816819930993983,2341268975356205881830385713793776831862080,329669314667782341296265610299314705729,329669314667782341296247582706665690434,36348613619248818930129712503493957,18724300373939304775308148649395101973584226230146226265222086062800050936857853711048054222722375,2880193821469335973430541766318724724397384,1677031144686099795064038543006562897466698,25962752094399687139712835882325324,41378651200962698327495734434960717,41378641290187205579067107781088591,3644650234838800511252675728724,41378651200962255605644567039120725,41378641290188386404914592797889878,30830530399283615249887734573471063,1287211731689061390534399006215223190654449637381281113,41378651200962698327502338215843166,26611383109028836191610010159289697,334986226650931676194744017943636219235,8141604095638547892120304075643675190909192072249525736809,3211666673355196804509224523548354820213675371,18724300373939304723423340684075279183455704545579587435377880889761164925101785218411209081066861,5620408538847735341439116704470729969573631343,2945653665003042088581688901435088437089648,26286993318060046824709804441834865,204715715834672574343773432228915320178,24015403003335005581424214561461620,96427611856398621942648690879728451308285640972216541248886135,334986226650931677965469251263178478968,204715715923870747649659740058528388473,4516285765982921018718397142395,3288099320875715681430851163516,43486476661956663344217073532376445,34401432944849288871359028661458303,24502874186638529325942269346518400,18457301994449190963123962970804085169130366480285005839134500688783387459379205149658338820199810,571202995111269127908095000614313058493451157514080924134479518848154902691096841606346390890850115753348,281815159470450015765102546134716814725,34401264526974473646414915732411782,334986145461851586930250754379193521544,372204042546194121397460360335843202442,24014927625896553688260121381279118,265862476172013705378482625205320029583,751327671079381300143742187551609514912241527158019472,34401264547527393225536329593558417,4753999269073712500858944394645,36348613619248819020208301852235158,3666789717468756055520180534594975302442822852179804280407148453795227,5268825141150053860269454464412,38944762048520955777487549569144221,904041075565377917918433631717740013201130757940319646,2931567749430452586125570872736,334986226650931676047007904981048890786,24015403004543931401038843735184803,285803329839493228493781202322612229540,150108592576136266832765600395168337681032271968175551080009581769061966502552461339526474853339207078,29856826164950110498593756398720423,29856826164950110480508988338771369,41378641290187205579067108586395051,41378641290188386170687825192129965,16414829489969283978913743081716961676645406126,5538277101189095128824643044760169450736257522483982964102251509053235956983143241037470912704039237828169353786395039161,36348613544294680244259755021211066,14808299225092788278620647887978696838375118268,29856974723799896564157659196331454,168818248102473925805772363052738967083143930451391,329669314608361220295993045049566205377,4199393671353677495840956224963,36348613619257083251618719209002437,107672989922924603427946649144337168615704443799778809363174857,36348613619257083251634114519373259,3049099504547007381474554782094345973372364,329669314529129430118501833881687594445,334986226591506925170187436274468263374,2931567750906282192812317611471,3248480404210543035688134415824,180786690857339584945564070951157765585,22068687851214777970012093631698386,334986226591506926498353009581555979731,200727545010072261828227523482348885461,3248480403915305045320213468631,334986226650931673833344533357150344664,334986226591469448026535107444248155609,348928272010818129802198241841128773083,25800472935574820990574969593107932,25962128096456822748526503732975069,334986226591504507318584238012697941470,334986226591503298392206174830169167328,3049094187148236516265884678856758157972961,2896566593230623149382910917205576727467490,26611393006504373730557868005103075,3248480404358008888690196354533,4575714142308998702820919317990,2236792334558610117550570570577208027583947442338276045961098634742693158587450967568035190248,446096283949101959950210539,353583896776798888393265819896591226349,1030085803425866628615685379568,11683460271360928952060639893886451,1101589333251067489066889520813367703064002036593366516,35537218121318102842157424604059125,38332784104114186549332307584421717633441682136917964570843627489427543894842164437151604933879836894946467616246,41378651200962698327495732555650552,137187071481,354245183993966258135752028319805183483,289791500535351403848500148974770361853,2814898825899734948486219871193763530479102,34888101785837554388561591849424383]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2384681422093881548921704046914917895448766491657681564806487187597190378552388947458466691198938978170099730805012770627221306712147888484595585256573792619521340054146867027785061192485787197847083160116986257235856196860494712818625104638027133117710643989491772999489698540613021045512841829285377412220927351046802551244969896655726744553623641528337820869036122052457033187001794283477143012631695390972925408664261010170352800390080725978624199127784815795079743319508230684924139848738987564208355843013878893170670013861087842788131562698493331810500722403147458153512493874588189390943039185135337316332869523565399378144812526548970582389312839244253110012650921448376453175932693859192570576112334376392090686887326363102979123092648855687857482009641798455460791409712673534010594467200995501451170064969066559977137162465065601021388879085423702144828278802522458435805937004954386366404829740391132109430144165844596265145112172161035332672518284301101918616661190674744953318367466530668797522508242804101495829933423286311869051213562556855361417793448489069453365068565216588189884065829022158887333322267626664000914774282034892222440513102933601223307935044708023896342538469941364307398666034563333917908023322702714945354083197881055291998550682466591986239005083247082561795873589126095138970542668280327745064889614967174588413180836985633409059070881461470118751067118989229100188483473753933953858456492334525393056785909951765244337186785538776719809304714869657722674139366881504824339946030634769465090608251177608748979725313260442511938244181117100815475827367826094430855233888362173373859652319784659454031448395562201996503478857166769904140968007342565714434348956470054455249958935679723843607340890868374855806223753623230989202750453245036128074544334538998536480402231547448621119924384145426066563881855706258166692070944913546833366848789077238930118567596440213262473768442730051315178116796887216873778973216262756192614628661140655457041470700157802593885565114322833117953601311586333090679111045706944274678183497519504682310293129157534363018736687464869408409160369733131589870989637610997050666054853687587725575304497167178264537348095897915099278292774025703331085002403507083858276390948171606207955684388995783375450578690330512680506552588713450258859226031103561768640508694917119300683207394169415248751361166792927098498683027018219075875824474803192132374691929531661023790231977234299392388367514704373982810552333371336453976022227944047107420803086052665009780647815608563176432241612762972571374787537945249395152383314353165821618962356372877031226411644873777237976468375024592003179099489464179733639176174765576478962140731351455464026924438953686037707761074442321086949963758003893703833198133621822473580350453055156924627036064530145845457728908592675393056792362521336270310164200005878488649585335517078901363430271824171591293175754106363487200742735395041299078440472798458232136678730414580210058037596860029369740412731514474394644204987890379880243089454831919564250538708878890499396308859328287274916972314624364956135483429221252912635609151838193139589497144981364679738477325881937013887411833368683097202094042803641966304804618599648932964013420982272162838756717229220331566201808964033048009012326542022676135063136210333042392089812306012835334105832682146671728381589722472434381468061633967379468219435614764404643239052994051763613463218203695688910497313225213509837772173567088739405258191836193858406033655990924620077737577778850119514280646456335246065459360354037747883226478358678414941463929744374087315830556037436670056947249959898322145400408148598205734393840247065391844198789052454724867086312346207114671644930152947000004201331365995505499025963155717570864634388270160750672171389657540027659757257227324829982371436350687012949437915125414771391888786983963399677132180237110896491603604090455641210046102877009513390901613104466276394156199293821080657965371453518939947034273984820288188223703283623692053258276688495276956412484042119123215772124979600975901705022995053658249267370093189174655764445341749981623980869072374544021224229116659411530300060942743837893141391534472820018197906774830110149546888528026872906726796259892191986143659858763122708112812153117651484255306751508977402305543951785021434)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [289791500574969112473386972039515608578,289791500574969112473386983034631886339,446104400660633770826765828,2232718262605941167089933969539173677983135903016705575752338390591866265059001369709603034630,30173966184555622394702254992360362523376558528231414494281086458646131856003622344204,180786690877151461277913056608269047310,281815158995070158871328370235706611216,25962128096455789640779783964759570,285803329829580036330057194135986017812,29856826164950110480566163481204246,121319087369427989526499044688662689905019254314520,4437085413632196007489959269913,2285681197990637789954607989428113033884793240984334545010082457314171699888713003184020362779,200727545634048443732645679314963469856,3644650234838908665820970751522,993845963730354090201080174089524756296421469681980964,24015403000916416018380011912566311,26611551471292030570492455897830953,3169205089899388377286107469355,180786690857339584946068513695331817004,2901971893925831704530549098773975979365935,24016086405474498940258565040117297,134472423808343525672186717381100637300792832267828,24015403015424706445376282910922293,30830530399283615249872344632399416,329669314529122173022133540928552867385,27098388727737259745465289083917887,3644650234838872628229469378116,24014927625896258540359344638301768,4437085412451604391172205090377,40242836263157024156127160138372683,24015095995414188626730668753360460,24015016763624011405781651561879118,252563705030939839788697532302248220239,3288119872614595078127415236189,24989711416483701102559725712348767,3169280052597579692217973642850,26936099727048771907200412662765156,354245183993957794326849152608494524008,180789044280397931634582743388680099434,24014897915335315691232747059418736,4437085413632196022885269640817,35537247862103076625400500556863091,271182714549567412066571908728794912373,29856826167367962083766625080088183,2285681197990637783621013267099033103449182683786258515976366005527198309781771048516436727417,29856826167367962137818616701556348,351586159847331051444157930458828609150,157130338433517982908890793244296364134971775293058,4679299420635888453825822705150584480948665789356149851040524583481352660176937785754482763563936027273959043,4199393661761154389335370634885,354245183993957793293813470082250151559,36997502145959058920225662143010441,30659633407610287491847980471892833495491376070743180975420569299528864792986354030222,24015403004542750683273349849847444,162184233775764140360870569237741704858,25962752021862366931282220647487132,312388539099347892855931011531362997917,291120890849837898483404235236615853726,204715715834672573900997489475398571679,22068687851210498055109441380161187,36997412994932974555168432090945189,334986226591490000208748862462601467558,311059554472671179879322269063951554215,329669314529122173021809283954405447337,2700778631646068291820592621434194481288874,334986226591490001536878406972133349039,40891873363221060489669272447751857,24014927624687332720740317417150131,110356576607101798486824804139141376371162039457462,285803329681024809187524107456795088567,5051103673118321141768980502201,29856974723800044570442618959861435,334986145461862468295644954169500767933,40242836246231324739686415571916483,2896650335486922270927977336381814061733572,329669314529129429085700331937922979526,3644646608061341673967591003847,5051103672675887553964964517578,40242826342710420034693485685020364,2285681197990637783621013267087514370533553150152806605284407919670569862496204195825147025101,40891863459698680045124049199437519,24015492156780269859370401106794192,30830530399281401352353118770599634,34888101777375073651259213396514515,38332784142194222869468385800528977404287085680065205851353465066574223418957581136302527678448088350794977482452,34401264525766285696563237355787989,372204529363633854591404245344308795094,354244615838900884223001227105633670876,2341300879343272075559443289259857728181981,5620277838513471104152997434859958932336875230,1287211732179710479923571814735222447685150040179250911,3248491284542811467755845097185,334986226650931677965757481639330191074,41378651200962255371417799433361123,334986145461851586929980538401551292132,281816538129596146542946794053580527333,334986145461851586930250752176412169958,35537218121318102842218997255214823,334986145461851586929980536201991165672,334986226591506929155026502343768938217,25962128094038233131441306458691308,42269383506330724808859309045880559,3248595254672073534295125530352,200727545010051708318298544116743771889,36997581370494795833821169830860531,18056804425214020322674896400897299084357045727054790529215832327411983362224920553840488891913972,147926982387690359901067363098391954304517325454037916472817413779551182205411381019700318162816964346,22068687892318255800852101250422523,54455112777958980425473,1426203646406363384273394833155,23853123972658047252902510973785861,23853123972658047144816119916893958,3288105366537777359709937374986,3169277632975053047279622985483,4199373111055454801342875604748,4437086614293694133112160032530,3644646608061449760358647895827,24016086405474351366305971874010900,3169281252668745956693143197461,3644646608061449813135206029078,3644632100508784434046025897751,29856974723800044120025480812861209,5199430377267353556949168985882,5199432795414176724581936764699,5159845313771883211573554452252,5229169955971864506967905408797,5120204632899912386988392814366,5159816296010221388152397010719,40891863459698680045194426265114400,5051103673118555368540612794145,24502874146737336648951355551455010,2931508511032147689380639905571,4912447133983047440458673821476,24015403025097441167866622859056933,34401432944849288853340232105465638,4912454387537965128235332671271,571202995111277281523041658168746735056627603761994776333817032739216862961285232268523584867234467649320,35374988619123491063346348387079977,38944752137747086576750978258147114,18724300373940276287610910582448249394277345641433064598079599542867205670187356930616191357130539,181245115454917081856219623747675640653334575486764,9927211731502641013553646596744858271055895739490829808546898628716185866351040864845911426773154646200522542,134471354156624449348985499728125682831998405089072,10073617124423572097711040064922122833145415159275481552900986602884210734733256106395696889781892998429251377,110356576607101796620902541725073395621210079106866,1256566527289870478860131469863868154465131803630251996895430356393920054947357506726653154233251801438003,447606166683197760683615782468577704922341420401486074406953391926,3149775534307368722154949736835290121326251805593882884340101212999188013090182968,43829788191502278694713,330041766593454182076880698,27422946905149825990960749471700795,26773830569670458164952863059580732,8762595218031459423623622881810237,8762981469831269181649889574098750,43162017529416284924488251405866815,41945072953197184699051416328705856,42269591506855611425834572349282113,1604372926958157698836743419768482128931013011853154114,137186285380,1666118846724368421419410788357719806023493,38944762012252738467190892680222534,26611363294734209913816903898601289,135576196938,26611640600556564756721445286188876,42269383506331905562609613042521933,137184646990,202071513781435932508676810424260284477953881315151,16855482831515917199931188909680311904286737795533098186689746273847246532764060849832552646678358,74707121767804671497303811693818190852070271963486778733610378153793076002951102270745763264412400515633052227415,24989711405600417246976269611571034,388070205934956382462777181,9927211731502641013553647021777786288055173513619601318608319951541716316519837821093312507213067196571948898,34401264581377316174745946485430115,10294433606401759137592463988491345396626899674285132747519912346255023070844076556575545693850189697726388068,40242836246231324613532849448195943,24990355211792098100055484337362792,180786690887057399443330880924664698729,2703749302401941072917420939115,29207858387111308239065902180702060,2703710616775713404783830341486,157130338079581116939042438092193219642108086228847,36672854840491326939714692990801776,40242766921589124758391021220960113,329669314667792014030970073047151056754,1365044001117487929582151035816812345350146132627527543,36997413005813306931700094663300984,12176773166748799625150492976980727700895405947,34401264526974473574346326309705597,1481004571746467187767210688394810408146814,180791964947377231140621025841147811711,3288119873500074831258585700225,194751516268134061732313154670074722448657325594504,350923493198474048044319940170211465098,4516285765540217175348414257036,1256612733161749563827814524312379463740706746273922577707684150886650769254814083453296134095726237030285,24015403004543193477223899436586895,329669233399483760924227053562556225425,3644784425604777735091068114834,66696020751470984332238641286424865389959195665997090630244243,116933333969616434252208668891460359412122296522644,7847263242607742227210763747446380634049648053007063193499,2341268975356205881830385299460412090521500,18056804425214020359738316943840652151277595972921461463768955542208417111571321573186363554109341,343610791872621556206735088097146541983,12176773166748799644962375064497673980281460642,1287202231928277182200142455520274339261030427176408997,29856974723799896546138862640338855,359576863403677153798818078271645521832,329669233399483758415451884721966323625,180786690877116401986188154424785016746,40242836263157024156133772509058987,265863855068840694855697824928510777260,334986145461866095072833575474259826606,334986226591489999765774803113902610351,25962722369331634455210688206870448,334986145461851585602031137876040488881,334986145461851585159093107324897466290,38944762048520955777487551448225715,247246143931453811874062899689528367028,40891873363220765341770689896257462,12177148849113675749581782675576498405100328889,301056916409315745814026171,4922357907851473458932661786557,73348740552325189605310,2204199759058853030626848636320646190312473735021188133520682135297538091522987093291520071616,1419779518902236076283606956825326985604699003209781552649792943283124832449300975675045831701112841938206405385079582258897025603521,16458891953818143569227199245614054489710499784,334986226591504508646749811319785658313,1481023850745009956058883831352976476477386,19960139378827648578792758921861069,2357306247030429951114795390928,2357312293725581489278889859027,2744207168724452118982367041917144436316117,40288013329350044784598,107069505615490646057029528997785546517995098511407721356564442,2989205819798157031505740475954141049460699,13069553010992042246355860416995210182237063697913593567199,1829385139413307590753454629653320608679003550586655863403632292616331932366533139353774954464,281815159004983350592168292084633475041,281815159173344406336611280158658566114,2297891170954439507351533885415,10293792991558618970985758958915830420836247158408393664601449125523296919238923791936634560516874520787785707,2236792334558610123884165292906287958019557999536352074994815086529666548694392922235618826221,190364379786527528689797573576860951731489330010094,571203542558091852273659998177375220131405069555260534887197364829925976973372561927059659191392510515185,2297891166231496493352251135986,338973910638286424698899163458362120179,134831242885678234715287371766528706132179909974009,1211817838318193479617090719041530540025137564429200665730460225802479832232551259743006834643978934130683,850780496270947030184693009000118460968403774504092543313112045566,18056804425214020500531545690324788118420824292812742970701020050863615168940835148028160734500863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20811346649453386252064687107746298025848681998602791781760638475491613462147974969651360507422088744496960456288871861977557458991904791638496293057378418708652919244887113512954336058559009300376679525536952839198436956916865663321646401929110270125665316323038494560474054787381991132047635338118081759482187183656479055958994533335092928142087335434974497230489598022010934788596047973571692910134615922904303822404930997535460569005923882141104456100705462675071046219689224274588480444511729343430642181253491522683036200124125216002359965381260135065908405572576334098764099554757792047910904700719794663326161744749255517683112912645997481677013697641225718394109327169211009356073805868135721833225378248595424522410613198677427289591152562456259797154397871732139355443491743282798497762988541015711446071981821627213599121351586126546058023673344674228506779181177508818723062829243338546731650239744716556172519701144157714355316332600835987399127384059737421284288604864032204712572069822371939009967508366763344328754451930316589062225079455084236334880355116321672877704787228900183377582881906980093670745141327642042508618220468741286889347630185948315552322323291656106170466608839907099229643599692706869106126108292178283779638595938899507562850413474405140084607904625798271793578778231730948903694670885589570227748057637442130146638976645828090730665579560271713991733171550183494442104873786899558715415351771622682663538920214130278764780962652843740046516115144075564095078873145337072144319965744461696086063685763914556002852121616959699672476279574362176899689876844768239901562717369754252891720396856631181344187916950090922960622333586677968024698026075168979941650609416975835396430005352602398736902802910552609404099993925416664790907575922953838428180440088398486127306584815770892716627106722155339699003567287285120407620329671345964992297918530077045975730075932714214881975215014366050289170680292999801736272109782869640571546124628728399047108624784139543323552407655316590514078455352961243304576990349654987719968723101532051438949940914493807123867328465300735276425040727957228902640870071640528270324907204291891819472121685393392217072173765986916752990286029633643633372927393795546685689502298119463610386565512465184623148214836040213822924010247660897386390524990348576310338102534781183002202452811989491483463568747770616922356083102548533340833096907372493998257295587315261992549906905559063977888228662109934149311739086251206564323184404650282216672965545805339514798384943251461208251662175675050539002524562135391931925893150433778946750734458320933331782545185938263474550996662546772910395435871691179647090911438560013464211545228194833971665584779886841849226254028901060504401925916120691803646292269288939251358886191537097939122837455002518755270596116959163919712645310343111455855900199783288604788071170459593290734555808512841803878896144301655483531062680217647718762696534969905451211369387554921820792075403434236721222345820092811429069233196122155781076371197426316055199379843890588726715806757371608175595190319294454840803644676347800756051178213246092595556475401553544199703673744983233458916674135588101173091056254459364925663031555389972350992664063118401593324544012636738764972184372742063689002045933058997439912626160897898303416864720899940417524373748355676776206041617442057732384913873675407152758047360600298944394861227932783078213054207712371127842211239143155549872851546853218563386296164000409057473392737913271941070768282179403098082367480539017511451169830469017523207058220777547516720347338665128458403668577105122112258443732759564518813241464727739285743725791290236251487779916431227265536584412930746106836446299584181582018239271395193273427826435191308109461551399310451643532762411846725609654825235468249533695977428782835678734875472255451499884501868666170415447236677528347636588610277108360562732419457982120170106133046073589781607534179323149970536434074534714924764785498628763756866826684604507388731577096110)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [666178500041927396965435626263901216190026611624804753625661867779810936649824874801803254609655324613337211467831298,40242826342711010456573848172533767,289791500822561956476607513468725762056,22068687843956943137421666868926474,15578673360389326224006584719939606,4679294939232693221370652563541134937046763377160499156717526956435719492742239895164039882322037942838728734,47371563053654512605215,41378651200962698039232371055106080,41378651200962255371417797554313249,311059554472671179879322269065293731874,1101588595408257930235398505713491330103924671014606887,334986226650931677965469249056102160424,312389269266093624316066273632409294889,41378651200961074779814674208364587,353584789212722551824556191695307348020,2024940593019823564578652218971113965918965191013508037915959213006101064052396096659843553333,904041075565377921905630841241999991822377204750489654,34015796365306567963350483925726583999764839347392801381504131124391155774,18724300373939304723423340684075287411179505532703328829751758908815966961172274005444574658533439,287035709976407346524287335371418603607366252009125594276665319555605650553022346496379392695765008388928811421251836933518235713,136926062179771098634704032333793105988,40973002991963080022816312572418117,1238726763766177081693173974253423466575065600498943273381142821909164080249326481960454508443452181682246,319035490701483669729178021451203647560,1399406599919780902522646784234539331885131,47375869029320257706060,38944762048520955777485350545692752,13631047040878708231298012071336017,2009110840776696811857920514226550019823702,330042799611146500409759832,35421207493800379324506,29694695638721719507238168057714779,2703769857682865580741826779229,330047521977629370054973541,223313615651038524261896317096352613364136175608684523962697286119330719292375327704193126,2416733410593332912086616512615,446118420186129790085994600,3169277632975053034082530236521,1486468365370321746775119793369729260951658,2009142084206316353665429595411869469874283,3248457433439234608620227500140,4516306319640423952865722374253,3248491284247627533779473307758,29856974723800044570442618154555504,16458891953818143886143477998843836195359791217,40891863459697646595110361531947122,1486422505706640579242003248976725815695475,886037200932087470627067274175925021106451420717095030,10073617124423572105871120152966830074519776919448238676722640596942152323134429250361912779418302454878541943,23773378450699958707557758138436855767389804664,13203522181380874157370691610346478247218813049,4549891071638355204385110300131858758770989178,9927211731502641013554643125304158932982099094889153706158282459040973931706783274409451051227298788764915835,134472423808343525672186717381100619281996276275326,181448059778641439907432735099429427330,14318200083846341834907335207573727594965735555,1229689590383736829329970669913806403519400279158681045390530025851899060994908918024256270146786373507204,1311118978059483003303806191895427639127131336662325381,204715715834671364975213941032007899271,350926333013140101358080030046031255688,285804709508811731431063030512051755145,329669233399483760923632574006180616333,2024940593019875469291916651490061427530865010707700566529033906057000394070112385930620934292,1023782637246374174374468139226923248000974142375565463,341258444614200913996833975057638725687079334980982936,2874788522477691342063081152862347763980441,140911798570491501165787385638741743773,140913745681813451726148126357649234079,8762912169371864912962428359252129,183443605544249166657239052229727033506,676071989424573681685740898527777121064581573399714383792428780399055406836424489412684983905796575780543046522869925,9119521700171702348887902251423719372109759761637260340511072450918528066134911463858625640395441827330758827,3288235946022209299714379651247,282480259840127418054408643319870986419,2297891165050778758643886168244,124955209241135112543784916013844223113261239043181891680866920735524110642697966107431833721976756408,8032388858218151860399957738625211,43243335325048703648575686997055676,1069699889406013868998261840064,1677031144117637729024191920768487007295681,180781498580257865092398186884493482178,1486409877147907927196495103754901710280900,22392612181561399754918322407315653,2911754666534079754208972740806,24015393153007870083274670648596682,285804709479109633116561196507926567115,40891863459698680045194425459808461,2379063388344007874102198938154536433005495072050002740237168597492859782933092681,177735384003760520365056612203318711447033788479850412985051879758,3288099321908715335158465960272,1039013191181105260634821010901139291547102727731177277169868917384405920859988545320746326362,180786690877151461277913056608268851563,25962722369331634527283676212894060,126832664939087098279904160935740543045010533659372861542526601657301061365936612964407662,546329209269126762632302446688593689638892361587204096438724303218,7185372117009398029274453119819309335642628121213823821926423788099956,27748455833808976500777612638624118,33816470357477097461256591263704088629934641651249507981811328620465686336634636835192,121319087369427323371008308165183199401885728610683,3307908780684068553995091122556,354246563187936337726579457820912327037,3248459852176353591022632311167,334986145461866094040086127722213677440,40891863459697646811283146866956674,281816538674303064078691374547804264835,30830530399282434243902862874024325,27098388731364037204315770187913606,36348306535164199564146639960578439,26611551490636024528170818059114889,3763492480381030438511077398924,4679294934584251287760291453176479203300986588979243722026809996267999839650007855722714358795161927808031119,3248480404210452950499029424549,40891873363221060489675868712212919,3050580465614672569824460446138,763345604262197422162390034312450912041594974215903677,334986226650931677818183599426451020222,4679294939232693221370155118658177929262703568421964291094293034674045430821688192223765777666092684890184127,26936753373896624423361109497649601,180786690857339584946068513693184006594,157130338433474778536818440094102811371147026143683,40242826352383154955397185897142724,2177956700724081650559300210336273569159622,92809696371537385252465391826952038285651376685542272642062793,334986226591490001536914435769689184714,285804709508811731578673014105018145227,6471137617292096751133777456745589411463418167251852678410321908865489,116933601584033242607243033996187017525720796600787,29856826164950110480574959842728404,329669314667782341148691644515498760661,329669233399483758267769845741233019350,2285681197990637783621013267087514370533553147960554176510642896040119690491748260882705127896,112498021908509621475820009055347863115289884623480265897679323,289791501060241607873256039778228804061,29856826167367962137818615896119774,13470597561009151205735280425850159129778657759,265862394982954168886102676221156923873,121319354978374359577964099074269142554329829448163,26611640619901001400292555427682789,36348603708481443163462066356263399,329669233399483760924100952772989852136,35038538815479412472563993149564209725232472280149570593541107294066169783583783253807376082910451780356829826897459424631273,34401432941222658986463332766325226,334986226650931676047007867593627015660,180786690857339584946068480707029899757,329669314529122175530890734953051888110,3307912409379988781548408609263,26936258217225494326579274665302513,898207368541421806167469264273578996169023922396605682695262425049556782783881380666993184329570392840691,343615579333458902830439810956124035572,125703770752719159187607211191646153839816340675061,108522206243236855642816376481875316316218940889597,2941617565413639643145854949887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10489293673411589614824888329338621305797333170483804941110637937666036626860717150410960319955286337633016262134885692110391119308105632078036304988655335043523240592878125039460154197773381131965625793398887478466758504974057669332392600872837863298235571112846663033392340772335873943448935305266715662010980826458405307924570888860973529489157013998155964543600898524372098222057573883550112642349242701906310070802406286824870534489174738291393017344222936905470547522364428781681728717506691858003262925843644394239433020349463321120884204445753429927701990160478704282196034800205050351032304986178665195833202918271846432241130121505787240374609118010796775676587525765289024149682403672356447894772446906461530552059091546113033521135015749787283362252480865387951818665475080282797500294543004153005016229031480535513611923521475429836074874229434733717367568080338856670105527604731603859480376063857464139840351743287781900006546122735389317474802776003263672434191274666787140777330793591588189337533594973308261100585938317790282827729255357697343764182076340110860946596631508264746338091331085621885930970039537909240300192170661898454531245364740850920280102398838711952052488582378213790584364777520020742702036052470015540967561327849010626060638428469818401145925564743966281478464195584916319307062950031351968063916798218829946027356094299966551051016419491488299075577665954322357614224743175123893474665007174913932249150635540638728916580047380589514068895577400277857676260434637824304076665228813188177412961760000617266880139654036832268594253695033925550760086432739132671611955326639680616270756503022905690306225898060905168649701097958727821903911347620931000895272594827941108188194889056435690967725219424553163231425513936411278981156561727831339792366757248134643611637542809583901633233698248887112633667817815147746196633795621856604894623205610967372523173820764202615562831141934124993634503169876017287873816942104473884038562094987486655032726015617984818982864945944021081991086058973934592920239926721338140954768928780867525128526852876318753960513389879677467601702232689771751181451244306895348741807263091327446660249100821928081051693200111481125952027021123667297823981150766494416883243654625647094239754197489833670540782882114436565723321369929947354811740850041682997534618400584136353935317132475516133048752597735624949288990681726052937875019347817992111092398029977668137050164084207176621988002420686653923827450951750772599349039207052892458592908647956143755089548695919398935564706057669456922608582633816894054176473634418155597114290036150547944678953593780295269276735378362758261207017445610615971834704136326691430545762565019578853771256223870551213280295679035521186614571469272867684544559854375100910602934714367983789599122053640006674738862404210910519269289754727226678342078373142497839079090464196142815836819726905606057055426173803555918031284352592005166148741273384940850613885900126789123165009279269410747050966878583551582805389716142180608782640767533546671134526658964159044448806442687481996205530142412398593692844100115683626876674329829779697812288879713602661228292340144179958444618500962674148045016044486019278076001999399793218127717290050041437796645174665766227131177814956047831508070467237093084924695516323298221449098120153631989691631683309845970538866831808505646310742366160078863149694648514027982396091061244583260916822724685862611796691404110976606788694839925962501915371608420479897292620714927764742610640533)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [41945241321511058780127383565474312,252563705030939839641123597313348868617,3644784439772255565238909704733,29856826164950110480574959574227563,81927092120364303596803616917083433467401044498936275264991414600665010787765677864276236314637293518142316845677,180786690887019920381739585985157634670,506646052782286946726394455970137815450218886815367313096240064156017702115953,3268310416200443119517873314427,74707121767806585708880024866989358343359741001353082308263496352143351326382846135875542186404242247690165000830,16855311717509479965515266589549891293999979184370993424375938136022763410129296449346099531061890,180786690857339584503274565343962733187,218001829652820687655492902081750342279,204715715834672573900997509266607872649,26936109645076196025629157068282516,36997502145960387247928571922225873,303084186705946492017247991068830636812,23060778196970033075746697498885474254476909519,74707121767806585708880032327687948113206618733838566684959951088907993560747123232184694047790309286597135277009,3308045391662868248526655527890,24989711405599531839307121832532949,5051103673118609405130481048535,353595011656118440685056017081438378968,26611640622318853075550610796059609,329669233478722805689761647648499473372,571203542558079628563160726928710570487454670539136084473898177187132639153902677985045998983674933124061,571203542558079628563160726928710570487454670539136084472070318793340082717882848033506529255832202353630,571203542558079628563160726928710570487454670539136084473898177187132639153902677985341309038234764942303,69726994941171829658588955923914864561456868962296885311755148582413652210751238407209843159025687520,571203542558079628563160726928710570487454670539136084473898177187127321998491005369699747655382500219873,69726994941171829658588955923914864561456868962296885311532021336413438486259300469200979215570279394,571203542558079628563160726928710570487454670539136084477186555871138469806862247960430771704225205427171,69726994941171829658588955923914864561456868962296885312156561995988582710384928309971011354339941348,571203542558079628563160726928710570487454670539136084477186555871138469806862247960430771719621052570597,69726994941171829658588955923914864561456868962296885311532021343059578445372003059153613832857951206,453163959367116858465828378419293142537386550925567943297083081884880000132485936961100038512531523334069247319055335,69726994941171829658588955923914864561456868962296885311755148582414382456729968527609759139343997928,371894766299326745943777856614237007042520589612785354975391115385818610682483386757449627699165848679507319022787561,571203542558079628563160726928710570487454670539136084473898177187138621328920817423622829736318067645418,69726994941171829658588955923914864561456868962296885311755148582413571081112822177178640086292601835,571203542558079628563160726928710570487454670539136084472070318885902204081467690181308277810750772321260,571203542558079628563160726928710570487454670539136084472070318777006529105677801785936346497003221523437,571203542558079628563160726928710570487454670539136084472070318793340082717882848032178327653727290366958,571203542558079628563160726928710570487454670539136084472070318787895564847147830198912694705561186442223,571203542558079628563160726928710570487454670539136084473898177187143938240903957087114282815181125950448,571203542558079628563160726928710570487454670539136084473898177187143938971070702818279270187496250645489,571203542558079628563160726928710570487454670539136084477186555871138470537108226690846319525387292482546,571203542558079628563160726928710570487454670539136084472070318793339418103884953156390236520939337653235,371894766299326745943777856614237007042520589612785358266802038146971889775998803312367166036063622420362756561673204,4679299420635788317189412674999996993433403910583368435214818478686874819977574219078653270253396433135836149,40888108580347524619417267641583778969549315215306615677707736050911381594912093927813382606137987783193417325558,4418462209184104963760120281312166605140298257784673095442751642461593235035192564110201455637316297678715946664665914359,208512837799821216434728765906625813167083071880986372076766231075527669718401062370098317766821541588269707178865245892663942136,571203542558079628563160726928710570487454670539136084473898177187132639153902677983717797381570021137401,3046561925524084702771428201383829561692328670107937627958404017387745630633761631222893720519375735559377973565871725562,394058394784798640500684816670069738026167597713886285581266220089313400717245544828073642526737357797912492829154299,571203542558079628563160726928710570487454670539136084473532801777799913424351756776866928228760949988348,571203542558079628563160726928710570487454670539136084473898177187130645311909000609908441670980405926909,354246563187936337726579473214343551999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 27264088980632184611844551982902006526364017571952070050142176615280738123252358783186532093258525984459394370882328454604638539950556278662364558313588138752969219913736982898026112720269183390709887716477882218857217947718946352523080940683948432098844503537041102485822161334942336945441388664552041282255934901542733641132341673315717301289592255077353061714918598900223661352107816178645693431995390678921799311172553529624876393279932222584506965675455622802640546601986161530960410188374854938900689471613992889061826908523243665822570809968053358292301631077056797576449711565560317876824307532107946923642838624687836225473024316449243998574483050809486730358405945469702658417367756765158606588904382145879914078436428518463849602729612980496927116049005219398727925353467028111376130701901562627127032553361563202396684797706994431102341479428949933201756269702234074993812934549733574384580695583332710649143014453084391815120676675400266776160772352115797983619893866232393306248712629471560879009747990020876142318335692004788314704987979836128780619514849332232126808158952548965792689025484145898339691909518980571420590549687318639610744524056343444408605538358039357869986901914708583846466821340222819648777927398212253333960827001883625834990844763868763633275876243865312511730255156997598591097753741695232254084920578543023375923540234004788545982078327250302943864397492088068362487501043433708244398222470008770575954802225876727807416186649121654477499159761982601374266736501623653419977917052950519902119654375909179194215474433334077574724855411854828265921088431804331286076323594024057961382606061096212732081513021689795974937441514177801785700377429434855242341211108313331738246346205390316903208599829514160809873129370336140605714037810024195347058705084636577214250957143202125643914064197737454499789022844245606001583793646289586438846686047814614302947285211409354013065546488971270609357298079679095087517386561310300762127204890046629727414642230897418401187579503332916601957950909922037246972952839732535305845940373867731324234972102625588833557337373797472769392024900406018929507801617340189052246430944818665447082977820156247642182703858508350258678282645326299967890512687439267584941204684282617653530423221980711128593947745235608224092174098011059338898598115761498346103682419751351480462792233963259771662344509274524793705679615551474671921154898396485808106532006902300397284319637873239048140622136297095774163199552367092015032962624157951182731384581200052117612345239994541470042470501065134875409325600154495456896017303631141281661841535608397062502079726137324444989992478095794107174911946077791631947808400737271698580708191012338612568107400645718792630539581770411675987851685563544043169218858177303787867154583690732408539496874718513320694392999934306777581982266199709846462141950187502016694231151532106446263828857826463495307824509119179885796799347917292613626327244971750283190912941994630345774121812693362254637059027535167567878799432039243305380177085400118401384731131929)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4199393669582826097960979569666,3644632099622890358545768160269,29856826167367962119804217386638499,334986226650931677965757479436548840619,29856974723795764439373782738967725,1604452579020448685690954801581464742314041477198617774,22749460752861649912675399936706391968662461640,3644646608061449744965485108427,3169277632975053031883506982135,126832664939087098279904159287825431531854483880568960560821494975420609059190350599527700,153395109028533882728388576805379616547694324270067271004007372990667962185627838200499409967248416025,29856945013238510939116907483536668,21073691127130314086293073639844467323063808933419263300034205187362486126952269246173081760889314547743230197879259162320162,289791906470754029510015992413751483683,12358966026938541713632423240168055296501873005062968188199,290175403747498319773965627,21696115886713367581569410883856090192613504910596813965335896,26936278030309866492907713909136744,69726994941178294982390347097823045243494691443148252734869292790649819271590800203359743627271183778,69726994941171829658588955923914864561456868962296885312156561995988582740095489252820122555266473380,877076629774086410166747934271788569830662515753605264844727098789,10074067314757755316701607691070435912825765752606430887451406877558306634741260240231299494291605019217206694,25962128096456822784548699386715561,609280296867303917101282889270540758513649034728208417858298660056047488492300407782320450600357949709738,54839703463099742184117926415514785609537552906651333455617458,40891873363220617479515155763830195,271180767418438420582497224612979154356,4199313872509557935408318422453,1069691426925276478632840240567,609280296867303917101282889270540758513649034728208417858298660056049482658812627934224156562441818447288,74375036238684560193027696444157807435748173184595754133093098151372984435095264621955381164756803001,74375036238684560193027696444157807435748173184595754133093098160679365297248877008155841648075578810,74375036238684560193027696444157807435748173184595754133093098151373146733988593534295889370153065915,74375036238684560193027696444157807435748173184595754133093098151373146733988593534385981156594130364,571203542558079628563160726928710570487476063303633842189308896324081398923043727914874666778979056328125,3763492480380742175149576854974,40242826352383154432911458860178879,4991224191936953688893709428904269893743812892493483359095182623179157361941236565704218153619872177616690624,7339766774710786916783191543477799480955482766061475166192029023051660794186064056789682124341509071264914881,4991224191936953688893709428904269893743812892493483359095182623179157361941236565698172196284168130617515458,4991224191936953688893709428904269893743812892493483359095182623179141009113574904109637891473173075154017731,4991224191936953688893709428904269893743812892493483359095182623179157361941236565704218153619876576736943556,609280296867303917101282889270540758513649034728208417858298660056047488492330123179704610086803287940549,609280296867303917101282889270540758513649034728208417858298660056048818044844461754004240677021199474118,4991224191936953688893709428904269893743812892493483359095182623179151917423365830688802739626153269325307335,895967623866062856052635501186016828420900973311372316464486426516458653636102840727770628317717486214600,4991224191936953688893709428904269893743812892493483359095182623179141025729168369088140165831105731302104521,5890275649405061721445152616230072055061679079125815190761802222247161049931760597058853663225319823606128074,15253321440568251042942494630461417261509067463470914543746611991058924584451233565918640891600331,40891863459700450932555125316394444,609280296867303917101282889270540758513649034728208417858298660056047488492330123179704610102199135083981,7339766774710786916783191482902795418303735375336411872419510705521901411042550758639795039262589296134168014,15482503044322155551746113194314627872540250699783667201255182039824107331660038643151,609280296867303917101282889270540758513649034728208417858298660056047488492330123179704610086803019505104,4991224191936953688893709428904269893743812892493483359095182623179157361941236565704218153619872177348255185,55317866133681257136941940725011369938645819204781243078257212144150390641172599726696782044986758219490874465746,55317866133681257136941940725011369938645819204781243078257212144150390668409811075400431712169185172022290914771,48102831394628740295493752034920622317647411830308384470369411631996264735991887796365992918277735621607683104212,571202995511803371749286513508078360505701119192109774989403924102563795750729779034418940751302013066709,26611551471291587848570910898626007,200727545010089185018760643022959123928,371894766299326745943777856614237007042520589612785354975391115403777542801972854709112096831091050462725968362577369,3479275619725248328994404160306048305324989914,571202994944366612275426202780331933996702464475005337161475829589890801850790991145205320159129967369691,656327998529549392757417177336650667416229613668525595017235041792471390619037507666448261351498452327061645122706908,41657524977319447509379147341180510025884494831069,1676260545301552901382340618968583327043327390255226336,22478475410929869639033857420580016680743281754743950457369037129858108638846843504815981260136953762779851157644918028082657,620619930377353003438787494655221045772672583367237616512649896528721469813999023606241239135701535407923679883009506,66690577303360200516638482261790904947753847081882024176360931,1039013191181001509111846376841588865821340393360314866812457674905713352849024907944237571556,895967623866062856052635501185112202831584100632576384838601632314757715110999181765257033122538737212901,656327998529549392757417177336650667416229612232881471753184090693293796137328948333828056901347589766635446000000486,2648463604698016819374578202661668431648409930377264733671,1676351158135453029134208657396451941024630504339283432,2009098880077712182611919666799948358327789,41944716373270625256885196192718318,571203542558079628563160726928710570487454670539136084473898177187143938241002997126403113553456099597807,34401432943640362997688000956505584,25962752094399687247799226938990067,121319355462937779869471894168205012327970356960756,100895451276678579776044285947959060860342116860571808356429040796226364298965378171217718182800367096,826535536858550925525354790485679853491448647959969422743597602849537294163565556341513076187586027953658,3327632183597065869896058992987163957884341146462395477732852375999958806777929212,281816538684193284142797183596667248125,4679299420635788317189412674999996993433228661056602803995200051956455371198447507638128416697570689871355390,213348395634735255198775909431195803135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7860593776812620698823807794684026635460358901452884138376866997121906961273454993839538154776062537639135065613661881791399345420692146397952429155612323585355440697566018019456655951564569677850032971011049073346072955759828787769184857873527364886725323003387610342139066490536407447697962213061402746156685682315138154006581462249684547615563045952772304570405813728393246109406471961042889172107824917334477522607472484662239729428460193828769619815470203290125998387436452633233773490118570725450761711344752202648476817789563107532652024572317131418552733423992591444144635846463804969006638454057023654166830483757045361432477439192288289879668566295732307519414688358643009515667068759806183281113072778107455698988253896641509501121190190735321042630700625211749991474044612543059592704492734156476707476880127908190531790723994278459820113302476793207846365879170698829917926248753137416229656211671829617668253724784952596794561479535577337926129835133953903145444852869819886050222654608015847878423257617007690718612445805550835326606376457865604163604752389823599819839709188302661225805840225223341329903608661762120483461451683400824569481425510072896258886988127324665675752883946744264825249975842596434017000260742261387045355437764523728654312000269650230913694171153214635575162801582437323666037775347738075810264034843858739970806753578374061307486485941880491109907471413113388137625205786481432208750401099910739096559205859766056197378209126957630962562338797734184441415466725496035061132673628446890838942389114183841912592302436059740675444699306385017470010120409756468948248822841502988194313749664594510461247191683841671558897802311023837709797469665427640963315020590976988480491135431073342156962674200516367869792953344054190185133016813949652299929076599351460825898211072885417506557900824911044117871672362555218309882704213172885320165642472015382762115518651918078091801704635989747144572843952883890081879032179413572255485556374703453220338658822476430503299606392351477165501569976172489087306192663186803602112956338508230929425709500339710069824335232359268861701251311618284893145464898199161921444116900653906694132792214170947935650534900581101130760778854811900051798335363729873906320015122933255439066946249435551744904224321501906269095982502799099054156553503950901779402957696386081835634642724718795880325215822848729644695090622058406970069007758511292973351154425391780886371377750336655983528527546864935301683270408066907764661368052984919851793320021639376503255352512477235862275952552586395313846693622817493258247944680211185735221183054181088424191477721812812262333851946266237581932031089705487267089171966022798828722694178439029029324211807505192040427370538585478648649479936044243899682180904560510322045742885697240774752029412254158976901674225274797331299063830309273998567869961580264293645690619127049790353355685717603641290620568010941653832024759863577180926432143408414257724337937748740893185676255010605812186192243381844185191486975649004498681646120379801134038885339777240529890494474003662663405374711084894452858070331379711938601060278914421113655843503590857852616196075951908434149401113418694)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [42269779647145509667787327188377095,609280296867303917101282889270540758513649034728208417858298660056048818044844461753266208762494120468072,610769579245085533233317855743700180444842678085169818960482277303268790742324988278033016123484121498029516996583241,30830530399283614961624373072928607,138078713589829701248716839051751477651551265743061125484933108458330698201081973174748854956842917729,571203542558079628563160726928710570487454670539136084477186778998372506481866657043318920928472114241427,30830500677841897014108343892352916,186099059659946522308851758686101839765,1131140821727913444065443261452697201093675054109009234324861291549791137386618118986604443629817532882840,1043089252548195961454939008175434171646205735254924715524419058562517521015344722717867876249,126832664939085285494815709832352320598385324180912453453605847748980261142106302864007066,126832664939099763039799306939098997512686073747261078693981914210199195958222033965391771,126832664939085285494815709832352320598385324180912453453605847748980261142106302864007068,15482503044323259831178056739060641921147711410196733328808756761853270221689448406941,27098388731363889594327795281141662,21073670943454443884210296847317400530067944931332167029290286536572334681136290197902072591325479852093270674692055425458080,19489287279124247349539727510781714392104365802813525508494896455657229327191756611503,219335195448358231547054783704747581360,571203542558079628563160726928710570487454670539136084473898177187143938971169742857863248815557145894833,138078713589839151968856835055017459828680483980194688406094098818954719543852607087963418951996776374,34401264526974473646414918148333496,7780284251459033845935591606885668621592901216200899382355352502876232739241979113599910624812905680741703618,397742645509565734193307592,43893491649858896056794203632902091,397747367876048603838521295,6037059560828426298188243757162021538747046527554219551519523133939594194769166423209363797047096938072219606,40891863459697646270785204509777879,571203542558079628563160726928710570487454670539136084473898177187132639072773039569110989563001753935832,13384634268446923723150613596861435517561944971374808616249420525231577826986744289238787482034139,204621336309722945621448038459299403909772506570716,8067730045904786658044014021103531419652405092736203923428,1388517565233986653698966164963379159736294,736945747171438757103057321592801000201525085700960190292759832339650328828187013243149843553535960129528,839303748584290493637198899091687248148210699704205267394887065598,29856945013239396418870038654001151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2677180736379083366888976905621146629064554107387419815226279039551279790119993458535616235106828038643750956401606409242961695286137223561159767051229246577444444611554247165782755325629073223953012263618677642241048513331726796666250951288898327291440357861709922546079312431744613415088213385433330298645530965883125463293179075649458019126130685031860787119388120211869981869990038841152052791427064209227096396143507365755776166703279573791144296650856378924030411754117335586073472154312895917765602332484086454784504213308150888929400283371417380020698754846175231199547316640098211678031347670571349397252557064988800021353052185672228745077566841201968088279820271725795708446940711609062951881021870160205268848844691987738615847948274327686878744156534336265202069205760816601383525882062956494326380006254611722944440996535170629346023335316635508731148732554381664695319567873674134602668328076143809630286585346063707050033896539828553138817466601168826684331178788309786906581520059774651632088491523245541380759943748373503015793396343745093224442194486704071126103734766900185683613706669099547859963364050550352860485638908237316252098177136444969620883233569628564979921898411251490013049595543613862329530347985263666636275493103834286113666105547351566561644666758432020317862287417910494688878832692622019276816514917579165502170334926616374220563839072771181235199780033887997167635946277258059730084297199348979735732884080300067783891886969860354530028272657640786049297267179773951327217398040592153262443053489292938012877306302381417658316612040529982429365153761316101759064876047100122388506156190068908536131537592137552565502330689601655158307760891228505497560740298923807227630962455454574448353545468504022037225962702623251713982063978022972676817211869990694182862543723732189293003701682277695983746103302126713775780860805069065803853657594641824221764961965190401042315358356798999379732577924209689647727648102422367247970465985764350055666127585737102053876567210695530503473020952449007407825150297169946307575136064581379410788439800768200152404754532547859679172341864893970905740759893670011023766708153951341950934508679887230503270444631626218480668637142453768165352075196847243788319565165593487116127204804591937121834488840917778127052641835513983894862329251422913070175413729142405207998612727229528572043232610751159123313658541238969609141374961504201604112703023898959397415075718715705836135897197370575560952083090199138789642976046705071797623310203014270265254667957995242246926408745276548804589618718016524450479488425535059293414419349985599347240240798111742048511808122067084570554312269938826634082918912422574581789806557452561536084134731854926861860173281380384214531772214174839039980051080848835697798627372272932182339346230551122338478981463577057676700461780836669641455022529416059435145537782124)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93181836463240932520675331510131761846480610435133,153399414377403160812773404271006114551175320346370146132246797496408728847262614804108050000204898506,42269591506856349295597520731349343,319035490701483669729160002654647656807,35535793401932841423062696892355294749353577221362424690765509714111956484716894141764695414926450908012775308638430613840232,285804709201802601688288722337874256234,2384668572621614244315172125321443119081089583464838964452715576563310523042031077125391053028342391397953044081132635797289600917870,36665756832581306436978679590711146373297222077351788403636435744110780812,30831689114788491701978873265037709,27098388731364037204315770993222030,6471137617292096751133777456745589411463160673301549999291447904608655,571203542558079628563160726928710570487454671141786899913639305269233014664906346558900775622108376048016,571203542558079628563160726928710570487454670539136084472070318842350049367561622297743722256637035127185,571203542558079628563160726928710570487454670539136084472070809540422155367088327036605531694009461875090,8511596062154764362620722158681013740412215449499131507831611571775870820608226691818405849309587,1200572908802244228688447651340610047937763443386734447591706359318207071232571191895260181633416235688341,1191613929833533011846217882218336270825276861397795849452106402914351903747850548113736671660329807225238,1184894695606999599214545555376630937990911924906091900847406435611460528134310065277594039180514985877911,146827716497121830187866832717429015163071910264156383926587607328965576242748111506500364051314483608,144640465772338818263494330490311393797718740833263171490161836722555623243548735583276850874291429785,145734091134730324225680581603870204480395325548709777708374722025760599743148423544888607462802956699,141359589685164300376935577149634961749688986686923352835523180812940693744749671698441581108756849052,69726994941171829658588955923914864561456868962296885311755148589062145285953058546040237370166583709,69726994941171829658588955923914864561456869035862658680864173006498170676026571069188632644243530142,660021936610461375183568337346039131210455837789487607378304611091672611884246744597911422560462582776580493086400927,2743954517935775102421125173410646567473545136077142389815556290265882402202983782708028205193903406747518614264155840928,69726994941171829658588955923914864561456868962296885311532021343060308691350733179643621599617327521,571203542558079628563160726928710570487454670539136084473898177230704735208769067951403423176676335526306,1193853674575710816056775324498904715103398506895030498987005722835030833663848690105687391825158475981219,571203542558079628563160726928710570487454670539136084472070318842350048799574921604286675744576543760804,9761701313196302433044216891132610730600668048570743598711655652986630228942657029270389071080797346017157541,1193853674575710816056775324498904715103398506895030498987005722835049443180308232587367807589684665754022,69726994941171829658588955923914864561456869035862658680864173006498170646312382758584851800434778535,8511596062154764362620722158681013740412215455486173099000238192476149686488583550922975885762984,3712298222218365823542094862911776020347184796627635860137481504543733112125628648052924994765560645305344828521572311465,571203542558079628563160726928710570487454671141786899913639305269233013934620754954973233549673102418346,1184894695606999599214545555376630937990911924906091900847405766431175666179128046324163881852072047518123,571203542558079628563160726928710570487454670539136084477186555925587637902199466974170809344496400179628,69726994941171829658588955923914864561456868962296885311532064908509087684615090921644846267649597869,69726994941171829658588955923914864561456868962296885312156562001305819410148656513973866735341773230,8511596062154764362620722158681013740412215449499131507831611571775870813353048226464963737264559,25453227270485988334317476306961158833872445297971969247652127816836873744922004683790001279065050029064778152055094217122224,4679299420635788317189412674999996993433228661056602804004187556810472311230838959345021938282200521634849201,38332820853848377894415668633599975370205009191375690170328678828184776434488328361483947262914183451841034035634,4679299420635788317189412674999996993433228665993518284092535016623901644706874229437431357672583513654796723,1193853674575710816056775324498904715103398506895030498987005722835030833663848690106720427507684720353716,69726994941171829658588955923914864561456868962296885311532075801532675440925432418155650668210266549,4679299420635788317189412674999996993433228661056602804037112997428499485889328913390323670817947873393615286,4679299420635788317189412674999996993433228661056602803995200417867071699652602557217416584565965002727596471,20989509021566199597799907661234169468506138758067325329233729622672921058147739780946797575828622639855815107908705678927131182389895608,371894766299326745943777856614237007042520589612785354975391115403777542891290182342464472237346251593868028458148281,571203542558079628563160726928710570487454670539136084473898177241593770950239096364379771385234568880570,17756431249283746061417726907407287818570090255108413837136415655371517480611426469248726724616635,1175935716638288382372315786254357160878425342917153302707805810027339108210866945023287751960985564455356,571203542558079628563160726928710570487454670539136084473898177230704735208769037725601565635535773475261,4679299420635788317189412674999996993433228661056602804037113728179318152670016011017655901863264761640231358,571203542558079628563160726928710570487454670539136084473898177241591776783449534119690266939511544062399,141359589685164300376935577149634961749688986686923352835523197161784809327686902364955686000759251392,2572472061417274668736947465801326577522437613942781164554956687910459728640134850487999568062894729912034461687606256065,571203542558079628563160726928710570487454670539136084472070318842350049367551715147995523103355098472898,8511596062154764362620722158681013740412215449499131507831611571775870812144122406850334562558403,80118163883001634858083151530352864674832716337021664032371104820958135496751439065211301126780661625698604130756,69726994941171829658588955923914864561456869035862658680864173006498170735447692954796809448807571909,12316339267172678195317905999506721296428481062076769426818245545931418763499114099414665936347590,1356792792903706820553064732639933680691809799915246170725382221721288184729643183364680819143,200601448510939502514654118261598552933258296926665,3359256246698671289800074663614489240653670332764265457992664795641664504097429516237829625686065173011952874081300357588,571203542558079628563160726928710570487454670539136084473898177187132639153902677983717671258790222209493,571203542558079628563160726928710570487454670539136084473898177187143938240933672484203132258061211771350,41944884762134467978513310139261401,40242836263158204837813273027322331,2971918885460030517554848927040474704959095753569547665003638677927649672524046815,281816538773324966971344563389404193248,571203542558079628563160726928710570487454670539136084473898177187132639072773039569111115685781552865761,571203542558079628563160726928710570487454670539136084473898177187138621329000050422282932240816592232932,38332820853848377894415668633599975370205009191375690170549424042796305456992483603528245338638832298797845029353,330047522103732358644605419,1238648569352448045175671931619320379330350712506360359496582667882908194796773946651098102775017348637165,26937743871005939483166649992389102,5009572180864874260986595996066686589270185391014065110327367923398226705315491754497404723124772560915505647,135892063635856911436197757665030162779678175659590647414112985463202164717969605333676603447026229755,40891863459698679828946869039145469,5009572180864874260986595996066686589270185391014065110327367923398226705316222000483388546268550279521739263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8477269264435977222773554629574973531889532223038841247052493320720156104649169959839021629664369553315694742895506112471936666800359581212371089081765697445317404786620037055995352828442997980312533914052422563153315087027457995480884329777481087925326706231480059854646530070524150113213033774243555888396706808649414485877926460739487478552189462270842315530972991454128309326293601262105226912434787447030890535862651190996132922310498504396886155419767034051868283233524296442706999363468464705845347166885598605199739011464007417830290750977932880590255019893788163429357729327405303964655463909829820270019371717561654703015266470352890350815261900049750455228112739024715495134721618035456502077321969286916061113840408063323794170202095326428262814045678581230234779476151598266795083356717135712049880947397930997865753418476074609495913813920426237874777958999903852104908326230533443849060982673200152752111582281122617886916514807709498020497495019005704161622845527746446506440829201028791925674970437013963850515655009283282554808915818708810989792151924564707690910922116895518554144384025539686526624301383999123068195261363989778182946157358698102816783750056548577343987109533503900820384371701529352784446485743256352291488957321805410566680104537998429292367502678776579540825196761372319592352835065631525086686090944099636210785730104739922298791595366123775247795089503813411644334944975731480831161040787376908677953005799525739523449216165656060163401596856202160258841732465796135652601478260328737481212027649445356533033869290000248982450798835624721436219742325637407325109888135439683459676509856953219798038676275819926524364625792200030619838636700760364310840146960564213812495934315082543765911656246100243672996921227085011829743539071135829563049454375189717424833564671998282323580409903843791023737159896812216614219419080444953879221638653943127688672132766179768926075474318407146640963987289179406754311448859600133648374910648230269589144173199967061790261772639637737299617259103850416384078078427989484070945574286473763286525066649727949855842143323151014110016072511164104605694874841115282914693458614597026930004567382999905078522088980022266761557000098899569274775636070627844594035304246725283415261708584203718900605084718942343823658978864155813797236115304708689466490308957164062420017503086641430833162342055663212846934339356818738394941439507136988719562421358659002546082121534089029413915887078910778168214009913590642550917869181712125467845387795613473915444487363391232957573025710168740282248307328505703172657362557533411912710701157951705593981237467720809393139245298450604473118373902284323198532286544640312719675265007116795310557179684260065685010378511767765050035323889330978475204386567433724152145031767781279628850372949838762948662282185041582071351760505122075695575014699933740651960399434089824476310547243016141344872607839455826320453030577754652431140291497239539136503159370865132776985119364391094624362943847384708954770262514751750068092243248051987962030090377731647261425954710781405868110219532190229871012329152901971756381567799091783511400089226273072044963373119561532184)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30659766805527493872969519205832773905393822632211705661271233182278208745489576337927,9112358713291313071725373440252381604787270391196334658756988959388601324182973401110114576998934,22149282682604647735483952634831410,4679299420635788317189412674999996993433228661056602803995203706379739855735898874678570730532832682927301172,1514050288667678364862809057401381307952605181878160560680784959693843969417804298865680397317306404094889196596969864113291037614750,56324936964231365374661036255276440035524601336751304056857856675128189606,611520041609481721311840383435012763297273274359329883549760082596020688893900063623123235249632531555142,330042799737249488999392072,138079314360639923360570259894025072642850846617095730587206918396996853117333437045468871924471931775,26936159154215434277492537510208388,9112358713291313071725373440252381604787270391196334658756979653656815867788853138442456479671202,1113227785304939818485332030807305840865260971509371028691199162716825427469802822308018746085814822871979,169496773159288726130318943305263227833,2703754143861522418953701401530,817178185066507785842864454028725025831353978047767487,993848159952413515280067432103012531283619866552148928,611520041609481721311840524238193275873766909421647654114256032243114066912338983953730525689173021664211,9112358713291313071725373440252394770028981599747832426866865691548594133385502515682898239136727,42593822820947485648512517830517721,74648442579282437047839535899665647323603467811597315226063332136073919133457298984094046735141282784,2800581211653901386883702574420917821027759293802347110855591692531992947806434983276665081095317997061530351972689364250843725014015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 607979802773348267638642978883577554746145026655873532297042402213242541708397800097065270687060727495629681029621523902976874545012315354768223320143708445148224347923802398941509734938775084355064665954785556723482361517380313178653401182768086255626484943992557229666604264812031224774333274897334121913242922181066228146901859292130264796248928187673221587307202878132464522322381223043930291262362813386299674973578225690632510981394167712258981152607870502517307148506985582621842298943265854653862124534875729243690952586916732671316054468152955021654419193029600159224834528923949821777016459698927328938015695373005331155181751823455733711099617274412415915158936009928006416696129377365398353219344806333435242813169723857868552580943964753107908434791089924092457861518919978507531612018398970507688588162202789283733753365559468631216947598151963274440789364458417589609701539950623478488487013633274666605039844799098649794764327658302435665696397255855065529445448716109821465857374809694482304431862016486578493468263557171653855022405567116795052628791285576366030262598772889620668847186249841433336350243503831253736428437393917313394909103811881125144349982615451235897442226034019625426535375333982952556467820832629281613585557683983286191621246710637298383334216338113780645417993571977090433343819315565323751066498834427879140275455240546377900302903688724782407927363572022535859277076760273885980865718021082703824141464124986139725254980434652542781160270965562832368253791693696325893093739706236409739428258681684805633126219256204314996065473385312818278143797017124978117071766539079493121655088076839129576559107087165881791194003423169362760892183065620923428917896597267158460868915773372683528525648865911511718281057751990279744421417702062348358398433639268784806949003332747237548623562687869265911491934889861778081032741834558670292428047743872348165109141605583523802049354600666264107369380954031387368696756543010853994712829814107204016274409197665689324292655586472107226197784294375890929097962253951929729899690001260385630227259976115014755954060650657057981338904051535237473196071249526658387770799100774717026439321602973451744216965355527257286326197332541364917228441911225206994646987962097212380571753520964510018970563203777074570509588777841588310646655811513327588516150272112780364513160163771878912999206809726477067888446355081574507688421088896601669812990882706891949833046731559542955207200979881793296063209310843300182445516323101699308036688754670491168000582520857543843362630813890759479811186489408273453252713493393824856371030735162036717097322147582898358463328743860031188849045044685704903245150963606858288529467857192170662189448356654198875781984543301556546931447528012685341395654257330403116081896180333256081201463420761240164001543942093419271320678)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [12775562340695495497062671386975384183206979589867017708676,1112348475743568490200851250030808301365633592675333820649045367798772102821093013642031506726,2057542120823859020105283328764357210965421040071148482143171959368073545059481438648623277359,16588386674299060927101706269405348841901778054119256471522025004265590631146199183607679774991711,9112358713291313175476899286390390293714925104126401757429911725388375102944248055922952576804220,40972864334215018659286595281167748,9112358713291313175476899286619566297841832946396250707137281432112986047710693502320972876850684,40988052628895667718126689106458439133032350442286779900858239258309950485010915135512765086233434291774954739734400779527679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 121177151255563403513714914266607322119533067818618021540395361603859873602005679589247111610618979288243295969027171243815572874347887025639638642113372320487509641558898725120161556842416667366914230860719390792048218902532483887123913725069667665132928367117736559466654272069637775545357447833643007416082305587670725158153017367145241674852680566821955561822721741570915491264042160500552863779222128371515851261793698490939622069988173413461558274812921806407422942437046751194325961906183722257264256616484497333956162425870976066831751276371334241577882945373867738490354043930503878301530116813769706245460971907312925862685222207252063500873779411034887363647449875753253194486908929338168489191621325837691173667164540880791526566700338401053895382807294327872578068945515823121880076941181066324634384218254044162942906661393673610822500061902603287875999938514213470146284060588388531255342676146094207874426259036733220715804080831883718981489978929415563888188687927984575887667483273674560306592951562868891669322936327650393967257573657649834849276060363185307393932360380632026428649442960344198131317794259255098174008712235608670482515551136430866584393837679920657384385474213751366054723721446241007830475777297451401595394000381352766558508637087057287618406176772394862434017754602286274148381251068585455740921504848566696943489584886294826592359826483787774967176321898120216782685335793564885693960416275996620211648977768854573394984063932714631685491441939753102268307736473146095828309136232629817422603295180972966496284164973148007657034124353630088330272355063614925216675215582328100690341452832008962699309174420648686604433682383913795378699783651191793551898947218717709708455283308145728322042790071827154430025755181211137831007820080891814662559593129092628473339648402998612900877070066329908992186420487105397140145311550403385772425960500729143831296189462723495141397817344133965882432774860934699881873355256592085147407008653804500767439526942374122858646579249241991770467881611876608184965620902383816708013388915476516180894990194466366211215624256648088980695969486199396151364231031877686221482135347562937833594548625798591696079048409135592435870628470287460116799421934687025286024580594797736153923977905337529750338628296133283015770103770076746343162323552643576567076227264369084451080109992333085915718746704960698666374100742164613839786543820015136173419351095872938598554731422792692672662707141880584779766318084162090637556367089359925875934285209904660021598405810142975661271151454189983965497912020782348169178964252619549316845477679472098700783062873007180628578195036386948612514199917192557363895309715256099144878468116820984771030744925948780208517091412985509812633994087809669263686209526694023108)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69726994941171829658588955923914864561456868962296885312156561995987933594044611910809075624968300107,135784726042916075463971099857276403975297069418375710528447920873872366791768665258829657,15482503044322155551746113194314627872540250699783667201255182039824107331660038645594,15482503044322155551746113194314627872540250699783667201255182039824107331660038645595,74648442579282436683574259222547510106417319044680373524537204554650585432577853439253005247631697760,69726994941171829658588955923914864561456868962296885311755148582414382456729968527609759139075565409,26936159154215434277492537510373218,74648442579282436683574274602288803122514446465424839979250623622564301335119127664131796117330437987,336186698183844249157649976522983805249956730660349717576104206807746568699468065576773196538093020114163582179059560,611520041609481721311840331551109202791770677614021619913008779711697595863796629707980759673013922801513,831034644314126109630350418674623742216233737615083508652151252852,74648442579282437715631967600272177684812220217708380694591478024826029981295097367484604200811341735,1112348475743568490200851250030808301365633592675333820649045367798762430824240270854349498366,74648442579282437715631967600272177684812220217708380694591478015519648911159093981799258304150611967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 667059930546309245364900865877865421685148386343919965783816006337208272308352060050395367625967838926585031396349558936494069922404899097208183694247383199935423490479494763888544575858653878389992175319223166122207739831798623093127282549979798548155827161990242826221400512013019488742370982586960321600782587291106784338615912388605337680985727650901751087432657198648738152377800986548943714428342970644847743855496396894301792128451505823937257705054947333662263869050525809048132268311257058645888217364950425478112446730155251935873129578064239309814345197083572682896385404649857773213697094685623156156144258515447861161265824950316392498610005461329225205787785206660483395050255363540578826413326815118922863142579892970817977572361242749548092395298138194139422964843522716401253861290501749366896891410425322641792957599109441536998286905382774753041662596464988051279637395756889903425069049589109422146933480728959229139245744830465844178422146372272906334640888110793020349869205032775215110710414053845845080471100711061029983651525803199344655642557170421348781393392879180716440599601085550859597317438914400783360472949617371815972146326211001266221092700307266967250478424142953033327269116575026308462504469126692932681824507724174155195342699912395224495359027399949968619897232470399304540053026974336042194451775102912738079382027362886862166312173364088793336610082395914920611798934321960632665348301988939311887022955104618587871558303025100377046689847530316679543104284417446360318860431918793467845483542888179264691173518452021213219415219993574893123420025034225257723328169714932133260238697425310391727689606484273024487364922204923898395773424934814957366574118657973784573069081946031645393354592500539540608233674663977178254061555681888056754579281302112513153778565409386819862030015925112775093933237292660745680303117781510175072561146951254289057554431618212524225228973174644743289748776299997919177348183266526350454500571941690407515228699689042317453968030879749258918534260672807054808622687604827550796132884309142053271279164120343496786583050718239736750513410971493717260533707835932194627556292662168115423068501146795288667255511347884814022701102983467763079369320014617719428118082240307263016277724620922675797052511461463387882664326429420781620513894247835122608381029901599276105342235537396618729323030979878344788632225614466848810231208535675811883158194670268853892740886606476394393046061446079775862003921167671089910736624691682413981105117668601769861574416747318943810789271147834517613902396019266631224041683536646516861111965233206962901622375068405686980109320170672719802302078200234121338990092055064846167901353051454133213155599711366972898659179821559276049713271512781471410887821017561940435481796659489217197454729454971313368597240)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [135784726042916075463971099857276403975297069418375710528447920873872367043974642438089107,1112348475743568502865832432450323031149341829381541041831151275323462478017817845281509714346,2024949545202522085827845003589520122302463141371979549746340942903514481341088767528354818483,1112348475743568502865832432420701940248845367654073395222635120305280504179472571610689546748,181459825131245593175280347009398647295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 116120525517820143579280457792951928909022413224162687982231355050306766574520147574046615559636630895430964368314503627952586165854338281420469834402306453890001991524352415718419765457439704576451545288836718015198942419447576296437998440780506626981644992258905063671033737824749433168622088660083929023496643790474070954294573890833855081866459228447489092942217901848204713870859146154213342485545595805703885720140641781489875327048536034468566427951227437439368369782585383657380212570147462715192715671762332445095634526599325498423558858743442212392427629412522004110355755315790728898299506075191287399821140488730650276111546167577074320947957362020582513272926799922625344397647451048738865384176753063593702882787201754230673387634907670799591451668101844021880187882381985344477957101237461543870233407014722145324812181146412998065671115167903577384043800266867406582851881010168198115727112502470755274608514694217445549986757999127827205633532695433203220941658185208673379372720727495134840151096683070900751627179525407591947665847484714155714080608339074170078433574821515987678754960276083802573905422004947024741892496668568693624698870681900188006129238303563241672027944726786508009618553858961090014353072995403675948535473303141939711430024038056897816122667482612209161409221283507937519350841986544584262246241862216794533770507298338851379861140444091483250312137792534570895043868190223853467035255788890414465731255202038638700947125237266947658750030193159214476016344356329806081892358849904976831060898870359084336571748222082408227224253396147754445890028899373587717937169792603055589577085039535728164070417951072334545240604980816454219541825024787361798536522646929986785107048078790740664535722768720514063049629895756518349927372828100836268668901782205390612107022531778443071112050227935021105377151485283915828429071515763445806081431699804140567543233162927759770342603773240259373970220375318772979646932940735983793501963384671876813900536575992395069463819038169168987023035653595946428740967879609577492545611558556585547224942987182395034045750306928157955708006135911735207582796154308615003790966973526354109230342130960659846710122682502544029886181944229226376312927011098693280163700135226092517458746159788121539495470203428382691249684950601063636782146393094360332926043141866119133117438426444830609545229747698627441769579381267341457151834250862689693551404379652563409200339597130435438544259510174200886687779444657981409728348205739940150640310762040306349483591104229690639558135888101574936895304119342639084285646945056350446090532762395233569521306145274126233465915575414330559609450215933968710049127809653276913920860363368136983230918124656807144175255814341912466343830635916313004596128915068946640556677798)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30831689114788491575878083698666086,571203542558079628563160726928710570487476063303633842189308673213183572693623343857782052238683673832049,69726994941171829658588955923914864561459480383744365501624593898093697808850790625478392564682959475,571203542558079628563160726928710570487476063303633842189308673213183572693623343857782052243082794084980,69726994941171829658588955923914864561459480383744365501624593896099531326346036105931916926152452725,8511596062154764362620722158681013740412534226531294616897533434582462316483232355933145972976246,6752631129017328609810819876496272664275574804174723262125650852452838442177622572341009277474302210015865463,6752631129017328609810819876496272664275574804174723262125650852452865679388971275990676459901254741432314488,69726994941171829658588955923914864561459480383744365501624593897429083840684610405562507144063986298,8511596062154764362620722158681013740412534226531294616897542740963324470095618556393629291752059,8511596062154764362620722158681013740412534226531294616897533434744761209812144696441351369239164,8511596062154764362620722158681013740412534226531294616897533434744761209812144786533137810303613,69726994941171829658588958639117172242774417512502504490786130941905164038462575419631009074639907454,571203542558079628563160726928710570487476063303633842189308673196847360625426727779794263472237359245951,69726994941171829658588955923914864561459480383744365501624593896099531326346036105931932321999596160,69726994941171829658588955923914864561459480383744365501624593896099531326346036105931916925884017281,571203542558079628563160726928710570487476063303633842189308673213183572693623343857782052238683405396611,69726994941171829658588955923914864561459480383744365501624593896099531296630638721772430480814221956,69726994941171829658588955923914864561459480383744365501624593897429083840684609667530592616984980101,529502791048184047197842657027664623768577691852116538167782426552218522926529021020204039160648810070703712982117000,126832664939087098280214215131953791293503583727596230311427973663996569263832983763266198,172635677713451532994912859257605876310545188348909173575618704244160495337619614878768828214562766805657249764195472020324067994,1039013191181001509108974872885865935108951931949620924914249686838679481992582063701337680539,4679299420635788317189412674999996993433228661056602803995205533256781074844403927652134546029121277637274268,4679299420635788317189412674999996993433403910583368435214816650962399844121674768223038239651577713267944094,1039013191181090439247398634424834065346379203594662120246717014382244612206478749177191967391,353593064326890022496570824041829608168,8511596062154764362620722158681013740412215449499131507831611571775870820606603144152738785503992,21073691127130314086293073639844467323064598187125415950480374783775092315009114782179960233918724419123570063915855145708282,2077903528526114895092094506340146969372863978115069317692963135448110176186215101692521851643,17022185705685933302113882908579179717568590810106817112584484676908469453267217557560985450031868,15083317760605671573856763339819132395176794167478884569236712867141372861722976470449191748064280246997272891133397872062809110906776318,30659633407610287249192003212227875038060510155332542155727101826066845331234987551489,8511596062154764362620722269270724842493757820827487624521531882048034301735469642391009286531842,126832664939099763261086549181464412823339327889089310236644695408102260290033854305119032,1131187027599792531519742453478742337903623659986616802357235478878506451594252163268715902187838613072698,16856000238653906159397101094885166240835087550294394874484447764117702316996542192905605982825276,1131140821727913443068914702152035053980505146419853515903683639361628247269020016868583081659425689283393,38332820853848377894415668633599975370205009191375690170328678828185846897484435436994359520005098915524809698115,70000534789118537194296715689547613116143054403068464336175403937738560782860114506617397930644056900,70000534789118537194281894302125236601989616445912942239820413853675255003492145092031105673499618117,1039013191181105265158170918825147629171426538340554139906771235470814956866096208001403824966,8511596062155614332175736167029089351907930290151410692812332784417640296437651429492782618749767,1039013191181105260634821334459993415697301635995024276301913858217924753646065322804551723848,70000534789118537194244836310219724573766910145658361099279849707008962870869709693603628340169780041,9358045556782049924416040025481563223299062172935357383215702020741287910535004187747554993061925730952260426,314022468434725911711053157446450998232719435295749653877743606145778714936459108743281424477121586239564007474309965,8511596062154764362620722158681013740412215449499131507831611571775870820606603054076348191583055,7780118508980880647012467637613852361633679615729731838848009576908125566136395499462429276291918726294514513,30343732755711160325528212798647139,406371521721171915254522016701364617340255016235866294453387276115464378976027025938664688730374367015883310628973447,1382959088455482743060231832399400340236019821529410441,291121134793357533458217373533487180682,1039013191181001509110852404047891022458070712514579083558966683846570919737326338375944350603,69726994941178792305626780405837768140634956085829584117926888497433320366205109032938681821982469004,139445778692073885000078106178854737678760224312330741672515615794498431375627654778487177490810907533,126832664939087098280133335291952339374119582682335171419407062229519283857012095375747983,36997413005813306931700097079225232,15482503044322155551746113194314627872540250699783667201255182039824107331660038646673,2572472061417274668747064868933124175393751388228766229383554278703098549970960312192342262649918290766237737138924923903]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7202103080657579613238911668809102642034117613246159613629426031688402156982950438785581121578586590596000883130523081325554152449076015576342466862682167603232402404415947003625735902384429393256669822971021689903294813844368168439899213681014216482833353073421058074679575581622234710061804412244222475793084815772807840345444629146274111717596175346005414986919581763409946392161286621724293133846033571563407480175534520577240536378126753422358759149166453036839314457483751184102254847331847384261141099680367630393083137688908229957541313716668435257044848385048405077377808541429851907215246631989764356090267449929341813945984832754111263866790463090631246239682682247972728571665437163317721221716346990018551123803918264891492093488190722346862161360479300546423032753071267418876958824836848078606827052328221637178007399176809800508622643669392134461213473456964678765516600962995559134468364477724076375663534599411167753512376982629088781572946001480910078785637748193045841208815802790010752827122562319931650825674961266842991652091911527020675351608871731348741242022994121522125953798912504998059666529992686683657076100778206585989732506389757455314036471170616983123370156303976436523184034762330966621620357433257465770776407701508224042078528379979809325021367744263411951341598123957698604547091202583328946045330769920856471946768265083701829233016327005954120789983407950817930565463086145599834809941531102873108449031109301928061531929050287684034544327434686586319602936861671760923232583135260676344512352136530180842703598129599668542902093791657292992379806473498504796426797609114952682832127586437829884265226074557910152422162449857236609288430462410166300899004098852738428330899003509892649629831898468694115348618101126327045022925893320013523194712782510773737572968658989332714777021530105879390094781420519469636168569350493336486937442263264819839956778214926467785812804396615080922502563434787893178195427962308775892868344602916052979381996730086659120256271911019725754824915771682123265187474290571951482743266024921603434531750502386180120905780885773206609169671828628247695082531162829711028908338778565053116973948625147881696331724214831460292064389643739355450430454437598210263880777163518525670685920232669168321501460468669800358487493313808176091519459543257364374735069213094339920059411974679624161305996312208267343120221607979494698921730706469626346093207029729493813158239692614086378708302342085477625108768495397171273016025295827168244696265130072439612066494999275168686695446215145794892933259012598344730991176965564045541046009915453812595429214702808617027500445414669839318295008624328798528970895943246513218593062099398402984749142572115751767720448187281627380434551970861474785315617143712259346450893646391053642598541763137373291235342621338454750191779554549595734445970578532373231206717435709123664495303268240559559388324304002064140419863648902095027914969142655098531383162803120373140312564247855190454531057797067043984238996422788411231192899655329441490733557151169220700440066518762638252839040713853)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203542558079628563160726928710570487476063303633842189308673213183572693623340231004719508779855621248,38332820853848377894452340255134957398466812841640779243514326035356481293662570396848422145109827380819961949325,38332820853848377894533826170704585612286426343462255079941498113665276419311750588526242185806881233643140918421,11770930754007120748811931916792258291142202997655942507673,571203542558079628563160726928710570487454670539136084473898177187132639153902677983717671278581431512259,4679294939232860087209192534420420695480625109097322639312015880240246479444719488361364986913502099601992901,2351396536292164470927285775601789166599808615066584731685767225808203872809562522198688105500919806565611274254372118682382834445518,4679299420635788317189412674999996993433228665993518284092535016623901644705981763789908356759437629852855505,69977216412061212235671858992774768485435977143713365304875981956996278043224832189355826594490555990242161449719122988176674803321415350846641198443739,126832664939087098279904170808767886972246786589187956886629631553717140611131331114544348,26936109645076196025618161952795869,8511596062154764362620722158681013740412534226531294616897533434582462316483232265841361142525151,1039013191181001509108974886385586528624726296487730422915226059820316687223568060583401073888,126832664939087098280443374678624571731758253355835897172153889391588164129922364450385134,18824175879755517186165341242535152,1039013191181001509108974872899031176820121572427975137346101214125362656647743223973588086039,1496454774608204464511978438566686694120560096914635101026192076156184,126832664939087098279904159287825431531849733732627801713737354485765204412828504354303284,410065459802083897680673176710753081134481241792512873290120214311726624035330751493875686729256002564920257995189557,31402730989598225724884714079022425718426744878420014795173221677129485032855214822257680313022659125717287651210206822640951,100622044936080703649762999844699563282981318450189205716588262928504557442156029158334469657646443966,126832664939087098279904159287825431531849733732627801712682451278704224491555237698579966,3742631031202427642723633180079772209534994127081962572222124043119703236846661119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 34530689079825450964442436170191514556890912090316752946997035099865090282311177991526249006008339089612664008917391947873723159452662461714511456669255326554289492418783244063005256355088059293723912976523766956550998338284767430946438970433795140602292432886144131613434945501512374045792089164106837157479239864380191952402541599587452114400995218922453422013132293964672597780862528393475862925200180447592525667907571362860405509637426955726290700105560092532538930829318179385163723999474560866655720586915269144493564407757867649456870297918583035181103085623287234572294458244598790284912212728093409451437181663713298466668561835048867155972079921846588783475027292988192903805397387470132355800986583631154060686310241457271344610018007831057554905768181156184752795916422566485518875318075529674593695557114178498166799565175654907518418122890783441921693001355110814164400048311598550068782365208747401565163525215977059437618745760827352371638895072814662997905339108751559332668645897369555474589990579633564666210347591542565799108335976288712271938563362145378748561611926141252210827993591030598218621126235365447982748354773934852649927886424710536051785477567791753873274607685154440925301910616802057497867182328811457283675421050876266880321905500912856837212650394583765528474757243289321608576091730903168784239701040211785496265514930074049643477215050054427580898227275236267883650863101929804382560982488190789953905663255654128467583162068688392305164138765420703164701815338250862098415785377839214616262798620498443326395652347914395378410212479359639680122904994189686918877411511928331160758060506043018107940321462663478550139005582461614456343075405988412353229760607684322714348993606633057560124433115495960497728808895546016296375072580252158463030657232815612014399210986688195152614828805435590389795401635598912043917396947639174308625292607462338145177447022866689582834559047511174840716103260030422225021984409274250648538146412548308930443926943858089554421354308895476578482303954957608330118739172772513653718209541684977882018126033626758797102431491655764737283952066030701864054790715669795873051084091486243292901636279287603602547517462238649816661696308219697188942790255408635850219746193341577010863979299924369537826852774945427456985822485591635693614542987808555800093553761875689768247594112398584819200142001253105885352918199380766997127529639580660354790314474324097046123935994506671429177101449957827682950321871215733580485273905026830257472886615262891034851173366664751936491417284803956918722178151242223025364320357022680988144591760812140602836472541544551248140614377103145541652162736909122269467518570196282764059566642454738489656850703483745811886600110300389227205999454968842216690980807978147435717926513438709701617599030044497198604316615354901942806535513712010074269831089268367807336314083938402486506443278166617)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542558079628563160726928710570487476063303633842189308673213183574721884126980351347613715298102787,3644650234838350151290476473860,8511596062154764362644244525234822050967235111807970744386479693736506420397233792460820156886533,5651751793342094284237625846803156644842501887365131373919730566078950236118683026958865022697164274250395142,5651751793342094284237625846803156644842501887365131373919730566078950236118683026958863694495557768607542791,38332820853848377894415668633599975370205009191375690170622998797092128282696133624464970542419276921426992541194,153389468663310784294284014121612980345295351788234891764056567598299967855082407309063033511164882445,16855311717508933589889328213811443060345999892205649580003292123870791343402826421400374278729233,50056818823496569541097799891449350724423979711000106602797877723599441372447887629433210708867044832852035350034,3288119871729151351594240880150,1552348246631817484834835518727233984152750765707176050786451704859308789506923507158286970395,2828414185323772349918767900305147444882556365365942042094874631167420538279204745889837936795201121111652725691031328353426646085241,15482503044322155551746113194314627872540250699783667201383954405000509163925953162963,571203542558079628563160726928710570487454671141786899913639929809885942289818945166281747922603389071060,69726994941171829658588955923914864561456868962296885312156561995987933673277610128351871735211077333,184170616407601921839088980378490181359641741242072,126832664939087098280362494838623119812374252310574838280132977957110878723101476062867161,1039013191181045975085131505002499601504471325858598755226444536814385517997766281834738593498,8367254154674338974356194746678245704572196717296769635535968810038597358902051020719459557770431541511565019,8367254154674338974356194746678245704351340834199471594338056622445732544423615533610007188005230766349987548,1039013191181001509111846134185611405338178231293380966424509482070809468716342975911556132573,126832664939087098280362494838623119812374252310574838280132977957110878723101476062867166,1039013191181045978703855715727063865737932397491693030674473815113924089710435776062904446687,1039013191181045976894604321393998312244635756730944470467130304713290276593911025939261796064,8511596062155007211091634947895415362893764698596980290617937097117480363406144419717760608743138,139445745300979166096665671287452445241304626964624289291520477037743160871547324953242032826898034403,1128901350592402440657538040569400505240918752744869553150647790525229046725400151940083024169312937160420,324960409111151193239786472208410353619187289344230880948299938825628351317910493888849256602185605282482846001164190567207382758,1021393329428019892838620469805797986349048331861431156914522229405337093325283455720367185213485966536423,69726994941177300335917562808806360293150893569607569010192386234090565990472737581683806978885922536,69726994941177300335917562808806198517013434538364788752051290908680016761473658347784412309399645929,127620005271664440212997041091649253098,2053459096810101062056873158075942618856581815811630373339168578464589658092601632517649444587,949721497678330159592752026030730789864127938285234633107846194912190335924755603438501455100026898460396,16821936921068347937425187356402002059829187136106305437003341592510419790663283286736524082786029,1021393329428019894330590179035155151981836879480685052869815468564459798230275178668486894580973103591152,591098638904756387345296362942151325381993921823669345617930542909085740288409531717492750695010561940571860865494770,1496454774608204464511978438566686694120649229806684705997785888042742,27098388731363889594334392350912251,5476927231745397069238715461379,251163716875149810163382915352344459254457209272192170559805410319419646837307881203805963,1889952173773910510422803786045978701649180366751449262381021438979366167565676301,1388517564178885343582880772555858476576528,169496773040430760419552602052987203346,38332820853848377894533826170704585618619468818273425383955918454059291285601991264018263064662184991963327082259,573444380992459049732363812783256226782067149030786866777318198787253251493713220545983536153577977392918,4679299420635788317193889191300654883930728030990879681647627757737164499836106724363729214940852453447413556,312768058086774813728909800472509624266728371641199209867759760120854951223229067309627313278954275317426024460563493127320612666,38332820853848377894415668634085687059235389667184365843129127831058068405315628733912052101832577417738425839447,16855311717508933604738759032800078590642232071249493387899615479523414801793094426482832310382430,166838073610385769698006578824107372384,571203542558079628563160726928710570487454670539136084473167426368460541311373557695999483075396756418401,751348862987041397653464590033461295030968032300445539,314022468434725911711053157446450998232719435295749653876337486317194791093733792804677309637352401355289403152510820,2036416516616338594455092323178541546057573,15482503044322155551746113194314627872540250699783667201255182039824107331660038647658,15482503044322155551746113194314627872540250699783667201255182039824107331660038647659,54458842099339046694764,314022468434725911711053161526491194003867629713015165985557792260176094484169814726904982996170389389535561637801890,1039013191181001509108974872885865935108913018737686951630294803382043697865510252896919334865,1039013191181001509108974899865559862200046189071090025266193257605123505798959447832046710757,8511596062154764362620722158788863400510435903368847863941801426437241095413724955083195556147176,8511596062154764362620722158788863400510435903368847863941801426437241109921867808126873387511806,21073691127130314086293073639844467323063808933419263300155539758312363782607778997777327488283037253987541587561266169360383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17577060540821667642891882179265582399110968741903392130519957909516624350947561029796766381587333125561199063955278006065475412525298678081533466315994357712518222775259106073735637620530647063666482935009137525258282284270585937641128943836075655130318012162219978496446784508896768141735199589082698242314223040421148646837397784000023591731199039390630921216885609170043322147362399398578185683439850375511212619710101658406600178688119278913548341040350838430575818614311453499097117661360779072657524048584358927866192369710985815759917539698570937108625576698118576882152802348830448921083857568545661629420377736122173736664000103208555529506737247949309458182517623597502170504812801774321279451706529215255628902015397185009432489561082500244078860358915417242589552018370283987883424248711462751588500104509439227860753296132080211340736928746937357992099472385233117171506735373561548709440956275420993422296744795580017624595891192539099113441360797508110686686870689648164888495575267081375801740718603566779334529765355080082155915773908219322650128376774512426687975191912879673823815644396162504256669440003291396141952536839437157614411619703902873470903357907803878052487523286122861892568769330597129070435022079101760513053007705450687381374877174485302172914749112033748387137832554502134877247752452976291281288124022915468836723050856102023289169902669868420810893591251450541393625701764356796205813377319162148948107825990070167742865144909855791055739902688635853677950675881346536353054009322048298157531965575429338016547950209276433598084459180356683390865407779229236269855696189595865413289432266976153077868591698385501904716351282393575284164381100707805936919208437756410251624098157675925954686147323852064549347615710607864200804101653378454131724225158338552001597087429729004763893878342858111663338860837994734647905267982623779974302312065949158455154015907486142570693517173527611317497100166349778005458099852683584371010529351296606395194062527935077456300608139589346614385884732705914669579885751051890816267978231367943606812744786744698960998693968604819077009104538746960272655045105417222918509804989328207093369511703429143964642870318199850788061140444099126120503076299272651451700476313176120839949026850965509212259836025671462243777485511367570631843994946788527477368243739253621524293525448705398354655097411252031108921022025029600228646202119685236044500901716452593959988862687650954941921944221873797440157228175052212822591605759014558016049301507776900157560292565298138151499222853066929071417819623363270715016617953570215781119852685262607221806899899579340231778358189315417329061018504739502508727868825842685099919014013754913084727010173332479008185434196453666344294189393834809545753387226457703320798392007642802578708912514510507739968785028173303696947659040187271198678733773400081514110633152960992432278157085291412250141807990476074802354303914626030028364158880767958598558416430023454504085620305384457212663283269969747116638924328814903602190127517383772206057201126814420880562496925595212031532845605092402077283506407954160472155880220570382)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15482503044322155551746113194314627872540250699783667201255182039824341538632408084886,1021393329428019894330590179037871790108910732091890824650386817631664716662848024990167916619803790520728,15482503044322155551802062358230361305221466346505717563492795160779650134534007140762,126832664939092526697248012173713850798087450865685184408505104384023936245802585104167323,126832664939092526476392129076415809600175263272820369930069617274571566480601809942589852,137805340648486626056828374092944397612416839934676459124834935366849248867846698234386987691702071709,124681802908693834575026912818090574505499063947928608021792264331706188150059015590378706569164599711,2053459096810101066580223065967041267068992570325476737915446971741994603351965144743363588512,1039013191181001509111846255521828863643461317359371428758115196989319631395660274836661449121,124681802908693834757152121464252337888407822202232062117897396064997533963656638020569100779062931874,1039013191181031153697709344225514570665742761059201695632072399550473677173115185390487187876,69726994941171829658588955923914864561459480383744365501624670133971554059034188284385072742905524652,15482503044322155551746113194314627872540250699783667201255182039824107344854715052509,15482503044322155551746113194314627872540250699783667201255182042775910662418483753441,11988654698373882641071473083435841755984989665036333345288174765499852177659291564822977562312257346322871039058466447357481475800315953104168268287]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2470984150251848449099577846479069285065163362303437986823872201685677183442835985234330203296063628418114055965466195577705987142657031765531168738969309390880161216656173258481500528631873486191162519730972737910554608831103442051531169030739858075464783083394763735191429276376828631673364404089243450567058151251192764278085245010288219870280211825108926400248475824995230400344186475603419845269837936900845309271761851274045060354473183404499582517179007544914075373547957605424222587892727105790203518211194202500005206019244014003114998740783874676412162534331673768870963318296404249028391692488591609115280016468380597786925606683386491728253947686557893202529517664991626785249539824252019996080067428627393765075055727592165354424050346739365360069916430252052220349478691835042416364194165133005358805496677318719248799719069593290508989475558093522703708326438581566414128293082623958995797099570670527017842274671417251225617856066376673569184786608797143329590991262885785347273125473820949400688708212907781061525773191697178130108595057869212435493956205417619878444181038435536116953197829492821294507251187239228020954433942706133525522459308652049451667935450463931134001626349338467527216561402034980186736793599445539433844577479052796402963119647475729763403552772666684971807604345899231296191783452143124119327821707492968327777494483462087960063024261834264711281748293207125645024009451266570930559946497734039789464260791867648930826702899770759395793264756335132993009811623578784981811881966342884284128368445737800194539866849056668608655771410889444834125254715325990041777690270004044852741800933994990642531786571147547521963561665164389977302748115233375284846858060197603244687440329247688746263979916941959874485851823356118556833043596553819215929804266501309556364201494386246506706420127155524064847123017515471660238928803183457704277117151461222120827223702455461133082574677956453214585953215073831273509640294493159218957062225800088004586672621518548855962836374669753759257956085347188461296012517145966574278706986758726413840608019072112359878585368408185498086472632342771144553206099088694308441691801370742062303907954133515422767515806131235384218751071178315641822554728981679288057414401096745866309040636792543695579222065872613779209460485700903236236437431200352507870249409892426872553629434216062942597678344674361365832610930902554131628275956986869317994629313536734935146480735251924210627518328651681545478519402458405905765369565028646480483512196908463357390280388413728428028034838467405899551898431779306402811669083870954023340432936935399434743173396705145987608514837348643417688955961020747241844705724403392212555017847592693137186359252530568325313955241105267722426698919303373480647374339851778711811590407487394069998547285011536949024957768227572171658848091962783259745877459453467607975461556816938838284829760)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1889953984902606878875257958290359847722198571750935937653220463845716227008869030]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 167 s17 12800 (Replay.Compact.unpack 167 12800 6614050030229980107507398623913694448446780535993929086001786120446808899602323328833215230288858648430309404523318123820846193146923305017283205343763969656426868055088823297791381728902339204041367607114181162783657285383627431079755198676985733467197389277176366433331334706382277152930097283396647062240573913105066508357198635316790895908350218311379054871133383530602091371687112008266350602952850265876002909946919108933456240946786965057104565975548044535088578404596771701199994098953737349002981686451472478142423994623126987935756466317982279714164364837967578680951038698475863485453710577240241726095891808319049504210093053637707906733399941246645163030809784139551258273550690383185130780728966378591108352224649109794155558817479846797118147894204986712843529126693455253734547165145215560480919132346245509475892450481121360175321147591850674753087164298578749014150972)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267037403992844409508120032061474878677121716606132954595336 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12966
  rw [show get s18 12966 = 62419173374090228267037403992844409508120032061474878677121716606132954595336 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267037403992844409508120032061474878677121716606132954595336)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267037403992844409508120032061474878677121716606132954595336 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267037403992844409508120032061474878677121716606132954595336 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
