import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4342023) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 44531361898505) (.fork (leaf 79715733987337) (leaf 79716807745551)))) (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (leaf 4342037))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4325655) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101822022495500225963294736) (leaf 4227361))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4358451)) (.fork (leaf 99513654485013) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65424633258023)))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 51132995575877)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (leaf 4309317))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4342091)))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 836910939368709853920291733522) (leaf 4391251)))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 66526426882133)))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4325727)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 70925010329689)))) (.fork (.fork (leaf 53332690018337) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 64328209031237) (.fork (leaf 65427989127267) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 59930564993069)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 61030076637231) (leaf 61029808201775))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 68727597867123)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 4325751)) (.fork (leaf 4358519) (.fork (leaf 66528440393833) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243532351) (.fork (leaf 69826975096895) (leaf 4235779)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889394241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136283269) (leaf 118209782145159)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 120407060602907)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 121506572230805) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609698666218192928) (leaf 4424097))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 102816082665643) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4473269) (leaf 4555189)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 141300197744801)))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 119311441666247)))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 128106595131529)) (.fork (leaf 128107668971721) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (.fork (leaf 132505178546321) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 4522455) (leaf 4538839)))) (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 1178595087991454503741959667804)))) (.fork (.fork (leaf 4424157) (leaf 140202699612375)) (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 127008962797667)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)) (.fork (leaf 132506789404873) (.fork (leaf 132506789388489) (leaf 1208304440598833874761887842408)))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 1208304440340565946931072008296)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204310421687)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459)))) (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 4465183) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002353)) (.fork (leaf 141304358904001) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 117110135758901) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13825064995)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 105565330604086)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 131954818023496)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743755) (leaf 3793035)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 30133059600)))) (.fork (.fork (leaf 33354285072) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3285139) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19932577816)))) (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348496920) (leaf 23690674200)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 31072649240) (leaf 31475302424))))) (.fork (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23690854446)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 31072878644) (leaf 33354580020)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 33354596406) (leaf 34294120502)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 26912227392) (leaf 28925493312)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32683589696)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 50 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20872495176) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 33354743880) (.fork (leaf 18322407502) (leaf 18859278414)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 23691116622)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 26 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34294317134)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 22080553044) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 62 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19127992432) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 13 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 4342023) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)))) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 18143082831881)) (.fork (leaf 44531361898505) (.fork (leaf 79715733987337) (leaf 79716807745551)))) (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 15944596496389)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (leaf 4342037))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4325655) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101822022495500225963294736) (leaf 4227361))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4358439) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4358451)) (.fork (leaf 99513654485013) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 65424633258023)))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 51132995575877)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (leaf 4309317))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4342091)))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 836910939368709853920291733522) (leaf 4391251)))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 66526426882133)))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 53332690034775) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4325727)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 70925010329689)))) (.fork (.fork (leaf 53332690018337) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 64328209031237) (.fork (leaf 65427989127267) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 68726792478765) (leaf 59930564993069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 61030076637231) (leaf 61029808201775))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 68727597867123)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 4325751)) (.fork (leaf 4358519) (.fork (leaf 66528440393833) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243532351) (.fork (leaf 69826975096895) (leaf 4235779)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889394241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136283269) (leaf 118209782145159)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 121506572230805) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609698666218192928) (leaf 4424097))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 102816082665643) (.fork (leaf 97318390292525) (leaf 95119232770093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 131404458745903)))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 4489647) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4473269) (leaf 4555189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 141300197744801)))) (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (.fork (leaf 4473285) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 119311441666247)))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 128106595131529)) (.fork (leaf 128107668971721) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (.fork (leaf 132505178546321) (leaf 1148880900271092483464258715728))))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 4522455) (leaf 4538839)))) (.fork (.fork (leaf 4587991) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 1168690358751333830316596068440) (leaf 4473305))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 1178595087991454503741959667804)))) (.fork (.fork (leaf 4424157) (leaf 140202699612375)) (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 127008962797667))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 1203352075904991068102371623014)) (.fork (leaf 132506789404873) (.fork (leaf 132506789388489) (leaf 1208304440598833874761887842408)))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 1208304440340565946931072008296)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217)))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 134706483601589) (leaf 134705544077493)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4473333) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 4497955) (.fork (leaf 140204713140467) (leaf 140204713140459)))) (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 4465183) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002353)) (.fork (leaf 141304358904001) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 117110135758901) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 113259361976336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 131951596797976) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 131953475846196) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13422362691) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 131954818023496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2482187))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743755) (leaf 3793035)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 30133059600)))) (.fork (.fork (leaf 33354285072) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3285139) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19932577816)))) (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464)))))) (.fork (.fork (.fork (.fork (leaf 22348496920) (leaf 23690674200)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 30669996056) (.fork (leaf 31072649240) (leaf 31475302424))))) (.fork (.fork (.fork (leaf 33354350616) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2629667) (leaf 2629795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3121187)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22348677166) (leaf 23690854446)))))) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 31072878644) (leaf 33354580020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 18859081782) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 33354596406) (leaf 34294120502)))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272)))))) (.fork (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 23691001920) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 26912227392) (leaf 28925493312)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32683589696)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2629699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2728003))) (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3088451) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344)))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20872495176) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 33354743880) (.fork (leaf 18322407502) (leaf 18859278414)))) (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 23691116622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34294317134)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 22080553044) (leaf 25570213972)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 30133633110)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19127992432) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172598959570435334115328,43893531317140859200334999466348546,329669314667782341886561420658827857923,1862084285640941804983915515911,249914984625692740376979467474434691080,26611551472501694385986224773140497,297767842154853557047076814216054706195,2535586541190792238241093783572,186104251986542214890497141950568992789,186104251986539797038821883895200616470,43974660955555465882030788471492631,204715715923834479875035254791665913883,22717804197570936019325552790081565,2795589178279578608743152335584827031729545696354209435681,43567507215594198805125342282715171,252573765135816230549585931142220648484,42512821916204311943080085215842341,180786690887057399296261342489443831847,252573765106100831984798803976665862186,17525943174941840493959206415011887,32886730854116157514563312765433374896712696565811,329669314529127012267222960764056244276,2177945403340812686520137377560824216293429,43567269502090665129625028923592761,1481004571746774251303190768474697601945659,252573765581478272060221599536183152701,186104251986542214742670987781759832127,196739373710084838569004015051107209280,180786691055414826934773596026428461121,180786691055414826935007800800579948611,180786691055417244786286724495748370501,139864739910,285804709201814690946484862031746240585,140940972106,145237708875,110339657805,252573765135816230549585931148931764302,42269670743487100654289191162679376,149531234386,129667010643,139865002068,149533528149,212692057414605377573633345066795798615,3347527697054309484932488564824,129667797082,139864215643,159520016827088088620920342422063812700,233962301564946960096503588171319087197,42918648374063510722972253082226783,101030090274871637800221066389944143968,3288099320137791868688260272225,3288099321908733349556975439970,3723878398533872701730916634725,3268289863133344097525284802662,1393966071032206892330924618769496099524712,2341300881777161219535163002824500014649519,212692057929625910616795628322530791620,233962301564951795799709973700011888837,233962301564951795799709967101868380358,763339390025471147872255084604825497445779221895352525,212692057483891333409445156183183167694,6253324182343232225402963919867152631960679755541692846288,162180745131974368052331511499049046229,170160738040838446568459869802175402200,25962752021863400093072131648688346,19797345269583599251689457998794976,249914984595977343288003923809345999075,19229546761166655046053559698624743,3437801323963545001230495349055374207587605070586498425230166117847275,1644360053834124851057981014944967000494316,1290475696832765104652269197362967413690617,186104252075675106644611919399380095230,92450327201428104341735479749694762736957851996452,35537218124943994551041024373494055,162181475219470175152569332468890636683,196739374185455023761037313553412002248,297767842154864439150520947332412871113,28162508936848840934840364922574890160117173196357906122198042096344273407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5832558313589560939352554370162604307737668457261482531768566008062274622843231225000694612276229169979405119254866259250169518136258434666569961631150816939739858094111675511170809323788833919647412598189876319411609980615140405597858699662093540271914280997989188797714730314385377077680661862344497999756208658253631554755783070827445168748343818851166757934238025761428798172093300535785133133735582872532133348963852805797253652398917811065349146840722787532261523164352131040773880033181265198046437428188476061786845010053123224707800063309869658644465515877662333299375554219276465644883497887423491928237173219120409627408860225364232458858539576544055230886915173048171997430976233254157308687245894855121212103191466192597315913130520599651624835511348057512568418851508162249717125519864549142186012782683495946935063710837322238329569385928021729659586393088031954474429034719160262872544325634937861507078993451871454175418244390469559429508843261744306843165822121567729674534931380555409442313625054292378528082825415475274488998594362342647509778596554869891945183855312516989832693141752360317484788581169766158181994427614945588869580373990091839080172319553923662737223181367070475865605589067683593125013772271001568681248436937943338268444421072368627476253281772965561366243100474762575145598678250319454791323081545003490187236168474799493563674692918882658387096585257908777826642689677380231722171036125701776258669865410696225049606228371171110345615469880766839853700431932494029771244009127461078739740142270688755189941002338696361089190431244583426710846282674490867998968922165341837002238544221819030818055369541904690530528738437414969947320823661188526605760259366472921762606261167646160032127437484964353451741251095595004317888009439221458034389614158461836593232554764353645311762624562023116285715426182338894673094575300786998749465215488810634794221654524697151805977359403538776436802618682504139759457427884050197782752438725092517342225410796041450276508081918987290908703246756022625633402307750556545332993499470778680954905299077659164425604586815303270124157012702289403612350895749145581114243392851506905965450847345460653027258191969389238123234496840347290956551624958897695395637825219918899481144804491136027021394011816436781629620599430721550241782191210734563255143620459660283475388781744503807599463537206959035896548135285548293928783279993835782405781821390866037188226599044153791344996913788869079394664697146485190218776333563343446347115187230119020057924196235083110580144515402472526565952414553734342522546990996055254692738418824312265754645475081215404695144435809154789332529126313139215231201642520799502379148307355322627196266412489802640252330919162064846161457133202495179356525589725857500694615330307606879649083787811320209844274554578521263787648829132737120398263687520919202647041403531160465568462995232353367492651980435520828812934459270350281920987503824150071489175672217824976699516149638637674734793243311919610278060753313585720022429125061496893614454033801653351638637415513303457988654)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297767842154864438560189097180766671361,209004190203027195483829063202642501465242642108880671530757198386,220668399459944399538034935507264639542,186104252075671479867369263687937561143,10544766670267242310718799113820731568167704322601132757561,43162096766047774152942870219264577,285804709201814690946484862032551547522,2341300877964058310528334680080217579885188,43242750948432238402841872903017095,320364637547854563914099753758651126658,66265298808847388578691,297767842768886324823232586211785708420,30830530399284353119650688324735877,252567355894381476621443718037472711559,3149471794041146863022618121096,13551206772312936293102216271884830692481225791209339426682749745094707605041438359130426545640329,13684705962057993440048640521819676614207325342695635201581085164182507166850729285871876045902730,12883710823587651981282096964677449933955205191544062350283149366144340491903326226749799520113547,265862476172014914599720371986606068621,285803329829594543882776625237187826574,329669314529127012267078777397937968015,25962722349988821341376621411570578,16121066174905281502780462155419321994926035188508692267301929498104726541569272413241817176314771,138792768404,26368261614224191041914546154443670,2911758290802637286683556647831,2341300877963929563555027474510490168103832,22717804197572706780649241734026137,25962752089568706389893164498195355,38332820838172078710612571573602593825748612523875413401794244238873600297836596347927031065820449083911143789469,40242836246231324739646833957540766,25962682735907564155164629111149472,297767761025218770251015761027040023459,25962722379007763540733579691561893,4679299413800329302770835470334096152965952390967854856802980956306170877907476904111016868545744342752531367,2341300881777161219535163002771723456517032,149533594537,140939269034,36348603640774365979220955191317420,4536095224758220198756466627501,41657524977320113908159717963498964063937754141617,2795589178279578608735842149644263346977369473755260228530,3961659608259324773984574608309,285803329997958016003047179914728379318,827662427258572401453511522205702636180408,421286934156902778335035461017164922084613738715309387385277977572,3442159659378355372243034257978643180934609140218221305992634899278083313440395422515096164712682552650646734429614177548324159342411997248504252314688880859804424460145663]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 270869960193937042984954173093187640735399028588858767584397274651639321489957446469642352173116066578723492994385705073745019322085113488962736006530519819815949025557608935649336836602131271441181770490726245681189710954367872483332912397679285978027508881949983953749953392734513691111545823863743791300122420910640065903596609830783041924775020559463295129993043622201276729156917502474011826181688598798355127796829918075178073152693922004281172771643109969655327396495357191571393256597791194682334674414584813928812645467688740212736745164754985168458909467556367534382241077806733164990099551367738382492014738935647500051501626993593678382511408436139970906612406243382809194534667989878039351407792264403090886548421905907214905176663410525507655400506535559093786341610763906567663675404371036094447465324140111717814864891571655486557358845118981384608859013776624271507118312097532778937572651069759246115402193799252408080489831095314176799302438807779669478710463693435123672530438497701727230001181303475156423549037563306917048936814979565361913190198257528031954810866950204738823567720186870265689299884403397517139172016417938405008614854143227749370436805832734336917034995263295269814720400153186472703333990250327466114056301233682059273686726726749984922242135816539136181413389917642426396142061839626112727994214543903072957009121152322724777177053599318879541505436867603962980112952297458816910940656646524323298513187797660980742391933978063498779871999186578711176815020908676660441994631614017569741590428082970078662305166195894825252271371487574740795413298488614207583576160371955088887046901994689746717512706954351736037479068351397570358767375472197930522280902536921868502746526596366062178567629740018574614785896575578356807704658113891460002052107491201693180301102928279844951828057526131530114227659726690045352931548863625087107122378481512680535757853852637487351178144302298818231264996605449626339833213250702501681268271169241201008997266966093980077385101249350948377715747162757871531893048111048350484985274158695455118304790778425723652900058678537516179565871664188987918028139161281521764076198064867741714483873572656965306047524613809138253084712646923671722625204582519666010831641488702458005346549243866365115003736947287601122522630570429981216897767434809056165650218307901450869679731021163949205855696045474675232011735013123645514047258235526073397319753580311613708768786118547397706973294285130560556793425957016345790644129511939810209713421602365902266670059507417733972344880634067582587982927799933728695301008187199228028800291512806453619860163549908467668714098327307254674028280616892838420727383364432264274355113025520428135099269263620690226744715175301911294713193906130927182956307242006141598958305808747762452236508370549814554981817223493494620822405245075551204325378950945034196188992722747365893614978737942686643895370644225194344159929749860095747820907433268792970492793711766832474642386629862139000000865914062260)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [42594189297145527381072347183256593,69726994908585222644901047228501972925105468957089258474549825036620440128609194481088344844042081301,24015016763624158979734246875468824,2177945404801393765991652593900755492541468,127618220568187833417452039377167062047,1372119534895306796652835145587593753400353,4679303900672185490629996740419859245090860957267885608973387863067809909937583363082125323922994772337333284,249914984625687903935524994637622907942,1644360048722908113336188652890461175059495,329669314529129430118844100839923422249,101033011308319874117985477215734141998,18590801185188833607681295585849221990159306337215743969985401162044333821723475196342401346147375,329669314529127012267078770800868201520,44542568424457712653901311507502130,51427853778960990174937152924989402430786100233164040623100987,19310735824332138836455026089268285,212692057454248473050364196373801210943,41945152189828673927506035142104128,23071653673477428657185445275283096862716728458637465647161574676902203919153733178443,308311653630080067805385806,220668399459952862018772237913366631504,38133366589275718217158620500137042,220668399459952862018772237907192353882,1654200045448356481091579134751566246640774632715983816733734099743006299443534955947464168542,2733473160643470340087429076063,30830530399281991810323858977592418,30830976061325863755319075577107557,30830976061325863755319076650914920,2494079772749277118355230357297796509035659375941294848445106260546713,1137509385371621685994188157317080332076561649256305819,914780033428878521755695561808149865862303,40242826342711010456606833787802785,914780033428878536263248119037070944769187,18323802805698719847381917872578027975833968271921162373742020961066556356000895127589531085280430,30830530399284353119650679734310066,3941850149484205748954369037493,291121621541477460303176515840265360567,3704068939758483449699226031289,2674044785497858175912212894906,24502874109260193320881697697502396,233962301564917944991317048545599984830,265862475864968302991017218532130723016,24502874146735860711267074377716937,1644360053834124834132871930343378427253965,220668398984582678007402633110841857232,200734117808355358642840545602935657682,1341494795064566258883899933265745061764940935731877164101440607977330253328815320,30506011845625926320801133582652650,24015571422417713554258430401975584,329669314667782341886543331485206189350,26936099741556029352577140663915818,170161873261493698349549149023181215021,29775706427637671673137684370494772,380176407275923842260080016913644009504578146004178272,38332820797849016772162620791658329264781005755927873430932120669294199236979441058396014985502095963926902707604,1889953982141180301465535164656908116201108120988564188331273400447034088778470859,32453915510862602248077773164025293,42350324925871564904188193846433230,42674843479529991630971349867009487,42837340469862738669863241236420052,42999599746691952033254819246708181,42675318935560134062768136188401110,43486615319706200879726026239841751,18624175982625097827718717800008121241949973595377566669515823687166556004938797704936510128756186,18357177603134984067419340086736927227624635530082985073272443486188778539216217636183639867889115,18290428008262455805212906075747773361319406969027167736779393631049168450565235471858888045860316,18490676792880041125437439360701168872063410517998103933961928781782501549857170523423540741510621,45110475893359959425771834543511006,45434994447018386152554990564087263,138791065056,138791327201,138789754338,138790016483,138790278628,138790802917,138791589350,138791851495,138791982568,138792637929,138793162218,41944676733798531495709248820712939,41944914447302065171209562179835372,139867362797,139863430638,139863954927,139865527792,139865789937,42269195287456958222492404841289202,42269433000960491897992718200411635,145240331764,145236661749,145237972470,145238758903,18056804426208606087082540159306833961508630206626580777498640760088778890278315058836660824413688,18056804426208606264950950576635478598784736161894408840066435955193613168057977911700126567601657,146310075898,146313221627,18190303615953662967232229015942430968671299239273871575620330860577667623139605093213095954847228,44218049870799285927118155486926333,140937827838,140938352127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 927964978380503286007759749301655665961491219028234536666004720681710397845864701917960699519998056961262421452605093608075527615508856910623227168760050867430296437632388961509797226780844619286405542651186177111807504824130681666323119252730502808144909967006786546634822766412099780010563172266072554897732967575683865603754336040214027851416543071499724708614407262184048262634088241335104151500324208015271848697782708255364471162000253349628945247187842008630768109822488530876960942020324949069795631126296920970474903794819142494178526918326445883187781309826346600458252133965606872770015658462338395478360663695247533578266387393399643571449447495214741277672923433710263023323973570167453632758320270504486219328406024232973294608951572957569178689008372821802115786719470699298219276896718479375711745870660788588636189563263529385730586194103450074286066322341023671245729319628757962821071194729401488299148357402575345357654532492900069319622211520577273677213366956278374441057944128918421206122867984798915653832346933498599226427756946346651088914473549143686716806125503233215586033459369552714875529142805430099159529740904852428448987631922520465640913224825810812474640866289295747866111516747926743594640680054576391854562348076751531710325773694609931618705771680815664594109600629439643397808889319879586926554155219768435167490874798294814242561724468685629977602244855461951001634103569136824258146510026949577960139790621154010779236294452677424529017109573476505097709436377136934362606413185501916834969794869954098771217747262951097767315533883709923181533944215757746326925941518508586810344034170409833577281731213067173268698673581099546666095151624927982545552775951479544785988100766336807128064146527400902746427128293950244187397533328973437484643641766587034292005657033159979855875449742128753945555540986590612753230123845971344456782918058568792576975182530483714443538028508494805171635135740645004851634889408399725724685993309041997106534930167093253629507503876052341362955506265882967765602492293432725230674869701538968227896859510331388928336735083206776880906184397014703232110216317087345792992459979723973715438426086564994468832519527186421895776453547937942362020030741921209839073086132478580012684868049463455577101919176142004667765363099995639498301732060991478824008641612378897316388686905931977154912274929889158306156115409233888342792427283403556102988264031512488430923802016639065669507942305142760052743698358766366395159173237080387939548894370783952940606112049969289183911400874359546719714562133331027919915896925447304762956683494390547130809512378790883865000278291189569203004351652656250987673697659176191361299394462785378392167240064303426299901160645717424069318408889219929414841317031354599656405339026862443964048972640472994532615818686566758256544239049176230818644516297845386505731247348108823188507169699223725641208896366451707873998841562172581573002239437559553766894266890710706201165643541332142555565763043460303444810246121761468534488511182314086949648672984617003422025259279081424615766298464048141047658566004324929974835484401722077514357089661228491503089807614869922269401654194391816609246353052435088882646689907781948919615190717347776695575958448056822918547180)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [140939400704,42593713841115384949275560861865473,142011307522,142012093955,142013142533,42918232394773811676058716882441734,42918707850803954107855503203833351,143087670792,143085311497,143086884362,143085049355,143085180430,143086753295,143086949904,143087015441,144159053331,144159970836,144158791189,144159577622,144160364055,147385390616,147386045977,147386570266,147385914907,147387487772,147387094557,148457952798,148461098527,148459787808,18457301995443776727531606729213624982996637304568453171863711061555445088862185161965966215714337,149531694626,149533988387,149533791781,18590801185188833785549706003177866627435412292483572032553196357149168099503138049205867089335846,150607009319,150605436456,18724300374933890487830984442484818997321975369863034768107091262533222554584765230718836476581418,42269848960903835281478738002482731,43243404621879115461828206064211500,41945350216704183943947613135672877,43243424431337890851080237217977902,42270086674409139736314939791775279,42269611266746657269405941041075760,44217594224227918884573400583509553,45191149885203199064922868645238322,45515668438861625791706024665814579,44218069680258061298283212308616756,163514354633383332758510378084831598133,25963197756440607443559670334101046,26936753373896771997326899487872567,30830976061325863755319075576124984,26936753365434291260024493385881145,2931520601028285667213412931130,37159692081219339868212979138926139,26936753373896771997326893313594940,32291636424574613711617968346076733,3169281252668908119266956416574,3169281252668872081673844430399,4437086614293784211702045218368,4437010451524426632295009490497,4437086614293820249297304688194,30830500683885788332523516058834499,3723878398533908730527935632964,3723878398533872701730916668997,3723878398533908756916214699590,4952064843050818288247934424647,3723869935610413541557664486984,3763492480381300689683561190985,3723878398533908756920510715466,3624840776211147409582807520843,2674044787859293618926168249932,2674044787859293621126533813837,216680227991626147812073671582868936270,4516285764802221305012859180623,4516285765982939033117443495504,4516285765982939033116906624593,3307889435804919377075756275282,4674761435005335321266384279123,2753282622960706511864854681172,3466384448673483194015612343893,2852291226636452418628463629910,2733473164185317259833700914775,3723878398533908756920509666904,2931567749578026538715247285849,2931509719957967308410813945434,3248480404358026903089242707547,3248480404358026903088705836636,5051104882929962842485103203933,4516285765982812925730270484062,4516285765982939033117445461599,4575714142308998702820923479648,4516266421989107470946063881825,215350837716757361801984392577199216226,3288099321908733349558586054243,3288099321908679299764377228900,4575714142308998702820921644645,4575714142308998702819847902822,4120135278462438794664872777319,4833217762395335503445597886056,4833217761362263787724288038505,4833217762395335499047551374954,4437086614293820240499064182379,4437086614293820249297305212524,4437086614293820249295157204589,3169281252668908119269104424558,3307908780684086572792722691695,4595523601084369933857034868336,3149471793893482829642153793137,2931567749577900431328611145330,2931567749578026538715785074291,2931567749578026538715784156788,2931567748397308810611199841909,3248480404358026903089244673654,3248461060364195340917863093879,3248480404357900795702069696120,4476666848432160529054062220921,280485769175771769356346497237945357946,24014927634359034497631122274653819,3169272794910591342927906903676,36348603640773628055414814773614205,4437085405367964597072870512254,265862394982951749853871815225852302975,25962722379003041012127721604519552,20771713044615929974310198855374465,24015403004544226530929624579446402,26936278003712760627722096963098243,30507200268063640538086415674381956,30506011840789484866328297576568453,28559851265248772581947881634043526,4679299413799928805195632420856729646579712616689610719109348985847314045438600937583518566882451967164126855,2816363965088748691798481551622166021014898579942096134384049611777846421842171528,30506011848043777960030392737830537,4549711394572603867728902718383357571207632523,34888101768912445249870628528559756,26611551472501989533895802172479122,2816363965088748691798481551622166021014898579942096134384049611777855218741483155,35374939035030261663501614721930930,3114405128405215571334709015980356638424259097627136956084,2931643918988356115240302417589,354244615838900883189965544579389298362,5620457541502900817219817707998975871757129438,619321109678213459414463727151246053021072015536313846519350143576661509378866867883332441837,1047163324500679621955828055677163930109917406481527301112143254358109747613022760531512104732,2896563935180329289225474785376220488996637,124841732147643277389952480011963457899418391769094312445427725897322066182210059416180534,70273941129712434066449636600159001628784554108875006201777336431758255605996477403545473389531600826,38332820797849562984093386132707304318858333029133978290708193444336599139864662102952943657762533150904337668066,684519688769783597611335250345600812914732148486398072219345562910010564885662657846307821547,55541879522581700097206277769239507006087057676269,13598709622500369177070847441393355911559077290753851080892134909629175202359148346339419614206769693583082700110185294165927034881034172462709666446324917220596366769894041579489878710271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 30564540891870548314421270999504855753490239221567522258285845932775156047041913933689854722324528166144412370781423252551086000179112066097451069426981505366581518705371945569721912862231473037691196725976161263537212049335587634986251302227912665466171006991850207241771179961794824533604661698106395745086506850014100888232695184612314603171891409209750105362196772216589866375293586578926729383612692734243387968500424128776673611030147662898969705685399841488981947281320148174316876016464328780640771047597236261779312028067600951236181773480732317313384369168498652769779918795425373267793306593680118697149502169291718221781889817465593571883375483850158909687566665859882824847531154280915031769043057515764662165009921388194326282115979237995213174217610977118851266117946272128417530373584955461051166924867463752706229912646229014040352563864231391959553110196464802679949310937546610008666015368917530916589142720529742568189714624232952342903538838974770632161714202500717165975249836654811761805364069247969044261494185981746131841869149690307419308715568998760701477939714082489801390518369401535581179137934896033902173138308331583411916919834581726172083684498684898702536709647860063000838679234635886958989821538637237231332374945376125492815614863284746263229476768634313271931272589313063135935851011781299255228602148204571264100318877817845730198588570315266123219791618257213298103954679612312488299124551095259734331172644858702367482550816622339513061431564303903083606335486322723709553474265898424954854056873118762546946191872729469532439545718467555657747730628521243500447449522913847156028188209563357250300810985090449353188785483300555158992977035937162037467242195657701626141858974335668690313939924038791644390476486816545179216352656751519828484154310984293471576261346609121563226709512415953567989080473261778262567200958652842971846301039051708381655135596463422075113495492339836111503619265171811392952682137162303159245100182516067086446895953460636561289543221767840978934455326192169768057425633020945730289793990691442959977733140897588764994997101902261055098215964072120400758767659486354093639097865390944806618233586773746258338552556430820456373993165383640600052574095044876166046993508848157363108697204608945128134301233910241640005518124220133883871458945293168045900780369827202160716574075858848928330681923632709350904355799196141217355346713935251775298961254207197558166317952823637319305940122118996828080741610928828227103713102526353888149372171284773051283806567022419966976651376444135564207133936923476393426476328410856980011781367987518833883155781228197106034019288635845667298469196673322022638791473314690915471425475966071592171837590410535128088215933484138566168020798369649561530190838389236849660983635457245225833908725472355936793974358177023290805561509679714695022504464333688411671644082342854963225607587067215172286864118160171677830548783380693288288336968181133445451497625836375805778709856335451655906015601925101726411196610066361678519829779189652085998602665302615242839733655095563918504992921136000973535813138357281290797103974857518643929062004978287865019180476186002595183868645873134801342095031541109715486857872144037529381971777875186560910646590507951560016507161200904324484888546327302953827760979760684024374392887344546636293101213629244456534124575886937226)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [265862394982955378107340423002442962981,265862476172014914599450145013847562278,220660853759855111717377115745044273191,30506011845625926320801142173079592,353584789282056866021444330250694629418,34238985495089327314007140776122416,36347989618887365047954577283881010,10544766670267242386942714080437423178983288814222006818867,108163253709872121097190598311940256327146248869943,1132597308519445540293295553619674826283068,232516966680735763626149206971243666516066059980667856671700346396409927407677,203386082170886125924148074849304647742,36347989610424589072672802137446463,30830976061325863755319075576911937,233962301564917944548451073376853661763,37484418632984506334753979539855428,37484418632984506334753980345161797,36997412993724048735567014506141767,36997244631460116396829827500611656,272548616055584780450260008505597931015767160993807776412951738438429558031780705732761674,2814898823222011153470953464510555282020427,372203474579307724337596985681841821773,1132597308519009766054439944276836610742350,329669314667782341886561352488838502523,12163171762660447947238513916862617852124649401321390512254,212690516020761455292052988652118087901,1341079759840499971006083916684386130050996685400185113,101028142846608019420924992286923790661,1889953982473151683745355658541891974863159044684100430511481872134065843356145990,25962752094399687247816819930995015,25962752094399687247816819124771144,827651797085855822818053969281104464091467,2700651025758472939899007879572004011415884,2700651025758472939898860197533023278111053,233962301564954213651421258353375975826,69726994908581740775139871682434686985029440696249318497824281465841850879128983600674565791252847016,3961659608259324773984574413225,150108592584283913414867125906128097293973801177803782132475626298920274770180543021791166793076808122,44175248058517481658447469789778081538335050379353322544471989074934405569,36348613544293942338457013966608835,904041075565377921909525202546067320748544014134057413,51428270575839545621745894412189096512128865554538175803431375,69726994908579253976595471904303786106861679450046125884061156637521336566734295258119020296884296191]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5625234112618842667147926397367198447646528059112530863741912395761305053894658828475392951028918583726579981879952924444778723853843813910937435510106910672275693948286840304844857148609443274847791654527222310814568140941224443111321610147402579282136930254308768063292326699816910814612139717902115123026075783879863746200862099506085158484036712382881424977323806957988760638579421402052151646748724906721587921702070019495286746751546186069335180079146496881398743523216272224442066949391426824934324668390918555106070482776399143843570063906425239844410952368911784687594482440734718968036596233182635570532326646531532650777139972153790763392534669322594034502127153103675366368566450983489454039446687339910184906441328191360168207441732622445104021215943730143362883722082014342840177876639429106020290432478111458595348161539485772345928085852425997012552140593735818010070586529425416738927276952241846033998044149088677776953430819936039896596346425635900182698995168882174488529017948997604587196443259771033031936503100392372738527325122620920694541805710661713712617857938878500214341989998733613544558098415324148864751781201637811683287140866844842968875278862728949001020501484648384179894420205773285523045206060298931411357144288236145219417979959847774106377625867417856673172699550189265564592280800314846218868099792120870509136941690833868903030889060250265517769659239800376316414681508324512313651140380385677226510079029873732977680243522445650059119489599995777937960584783804360941328933215282656427382342015046814629690241597925223799095044711943004090538124485800723979475358297594541865154677453629983049749836820599634392555574673442797335698559985025149999776023062129330640769927407284363198333482709530624962389291742420330486163422620387812394083931269092244432173641328305734843850611649090475393656807618963250509996152691659964964893923260120869743801159029510197555046411653389271840491433099150079107101005982404560116199329154378529127741124906886326662506438478397627277703373554507277292879518092051955220000892785579992916123316802073979292466326527750658605123100534337990975187375214368335968508315393653386893893046999083089862109822797233785413291625818209331120598056438629726102774682349011328659671250069082732997535478448937289503609839489627129276152786088536364396349030591028084675254626305259659256997961264032218302538248981901682295314679819514290905927337377657406911595862541798637186125936867729223823653231442376676803626582961687409957381349059446379614984876954694980791112116546180028062700359329173728337186171294555031768824891721269463474626155131754265574182195994387207823179702352037556861782257083587760068244843050870539974440190189578650753646471218375463632543134830379494259018096395032987169034508626437143806197241738253842283807389094101396929340624523206069714117520040339396511002426337149912078829972116271807002095610100599854789939652861406749328197689544488)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36348613619248818930129712503495245,110356576607101797108096338201424233487612941474450,153389468671458431301425879246804529342003555324143600787114282208535204268979606906626436558611389112,6277679483068286490170270931184084822561148599157893372609,8511596058176178463922687065453769825212364151091356226866218804861081261401768699306632821185240,1039013190695334285146812385919649636866734690590619238939304219123621326977485085555120249565,2880193821469335973430541766318724724398844,101033011130056508903720690379796519678,1039013190695334285147033484447204859006443099524303893694961567377255996736922915796550785851,4679299418448537588344762061082904230418531775261671228995886273311322780047823329984678065945881288686803858,904041075565377921909525143115272847847696676619230158,4679301660927810431522020195551950188099972975146399135926356623567585370276218335902513323180118655260269566,6779883907105896957498015153615348197142666239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 848450030369877675231386496190112605104622906546916427450387202752907506557856982943480450897713054165723748689030910795305868315808654286898953147510541887493158079473509050878994067469141649551802403657779321892519842150078385640584963254082027778121234611211289113894739530834559735789902243803202352618936011740507103993236546192527378325611981362050432262303351434665191142359443320309513081189650471553337306334472186887066398856935118360018106149505814114204858271039557144836229512470973850908903260141013924701535442793897862042012410359636947581479743860252780266717710698221714952902862693466595334776508710296494917302456694525122571418931444969133213940698926337211597218482961167916980735078544612475066334433822474611221558277797748863628256111510968113479487258760173908589096967706138922009951431502708982860722405080219976982900539797646884605567753651857186329245095274006833013451441853345056520795149938907183407844687584256245140909025885247767845639538324693593742016115841393172749313547569207113304886409704947117418395199080561034894997485670534707445474280209890385786243987612825107440120503601720490823907059873897783477083233070167636516228382526078832961437102415974781744356346027948075103741949516090866451161976699004412206549101744400818927093907540761970658162081946545686670113146604323372108946322207714939705441631598064754455630753936816186589716966962918011585190845533815069400464513039546700616551074628186639745350307957451710909622702892244687992356526092508251930997479508894108106567223134826612492478434444513220552225255197746196902399860486055689023249062275901727868976922680821363495074943399863934040371445013754961593003593452285492116844905044294919692532610405881337333290727405093742798987641524199727643463012188321386794540066082417411823528990533620174528940464594470233892829207743139393853235395332484761916689900006784297101455832029485276172233861099033680601017895770503894593631746280403275431268906089042435095559226305666934555489155958628215237118069879216731189022866370551937586973465096109326519515878215992049608314776892137201706928069608291162549628651332972572776876840003348022735026708043441533584176749380634073790119757592614527043198050414444359350719942257583910790220567846524126138693281163738473778584824403818159333764604688338469652860658977737376579463465820943266808596803702936319974151732082708687976022476051514627747464851580438245340658330530935757325667060183914722550056592689806708344520296437636161991664756402735758309301738451577432715044601025013150467995938409623329507110598414254244409375983089028168065957522668792379427953339040343132563408150454639754914302842288923271282918783932489949363498589714366128026313530204831954561893389355664685510644777684364097610795783969206)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26773880095735248403402004212554868,30830530399283615249887734573472885,2945653665003042088581688901435088437091447,2177964678688214697675607771651148704390265,26286993318060046824709804441836667,265862475865002155865607695309296114813,43486476661956663344217073532378243,233962301564917945138945061923259391108,372204204676720350821865744806572006533,233962301564951795799709984695933475974,265862476172013705378482625205320031371,751327671079381300143742187551609514912241527158021260,36348613619248819002193903611190414,180786690887019922300633359198328102032,36348613619248819020188510105640083,41378651200962255191273814338542741,341258444614200906683808091031364788934652587824749719,2931567749430452586125570874521,285803329839493228493781202322612231323,24015571422418008684149211246238877,30506011845625926320820933382347935,1229689590450453821678530913881721225964526869133854424417847706783862580291302280375538847312839088118944,36997412993724048735567014504176803,233962301564946960096377471987784621220,45191318289781158529746954191281318,5051104882929818621716259118247,36997412993724048717539406822775976,108163253709872121097190618865302575331717933472937,2931567749430542671314674818218,233962301257902770176578692055997324463,3049099504547007381474554782094345973374128,2931567750906282192812317613233,180786690857339584945564070951157767346,36348613611995263976402144514284724,233962301564917945138872986736766786745,44136801381671342480893399403699386,233962301564917945138945061925136899341,329669314667782341886561350289278377230,15482503024420058229253054466356885680280489914640946781237486189667712373287087611157,30830530399283615051696364278160663,862311080207371770828475226045567417779263266879826537581291838750,3248480404358008888690196356384,397739251164516792961965347,1030085803425866628615685381414,26530045435023261973509337843342631,52093929536524157820203,18057399242704628051857503908620062001759114156557618443122038183612785449669762436888850681929004,138253991962742876746046859520825105710,234617179610039283159018800368784088371,41378651200962255605637963526413620,354245183993966258135752028319805185334,2814898825899734948486219871193763530480951,218001829662727834747198721987784580408,26449272401930184010181749831212345,236968727547448260767086522290024252662352056466834517009813839166,289791500574969112473386972039515610431,26611551483382321910427464744836416,3836087548218650282393803440915119821295820100,3307889435804919377075757358406,285803329829580036330057194135986019656,99639967436954155279560344552999197373611961957568040608996684,37484418636611283793597867063975245,200727545634048443732645679314963471695,41378651200962255659665772335013201,181245383063859461870383145730450198027520330603860,30506011845625926573000522282573144,627198254804636719707656956429641398768126899442053825202151717264621103601280249961331867737225596869979,24015403000916416018380011912568156,30506011845625926572996116450418014,30506011845625926320801133582130528,2700651025758472939898859693068292361461090,76562286963456630823688593314165209810562365654547586084247024909867958451757080864825364426562575716,2901971893925831704530549098773975979367781,44045678570476938492504715403787495824894427253478730130898756002205645580052305213771588734715382184765391963318931712744809,1644360053833817841928238240636792017689962,627198254804636719707656956429641398768126899442053825202151761866111500662526533032768449062745627794795,3723877189608053087101741964653,24016086405474498940258565040119151,15482503024420058229253054466356885680280489914640946781237500697368095767372092251504,24015403015424706445376282910924145,627198254804636719707656956429641398768126899442053825202151761866117482188507559108829512329625614785906,30830530399283615249872344632401267,2700651024622568841397317967286723029671290,37484418605178179447921781963693436,1287202962679106736687261877917840783126101621098421629,627198254804636719707656956429641398768126899442053825202151717264621104412616259069726189259312941079935,24015571422416532836517127920328066,353584464743682867896637870471059152259,196739779833647096794409754901029821829,353584951580955029456525739244800515463,24014927625896258540359344638303625,4437085412451604391172205092234,252563705030939839788697532302248222093,329669314667782341887047811617607130510,627198254804636719707656956429641398768126899442053825202151761866110836048528640574831961130418468658577,24989711416483701102559725712350611,24014927634359919941346655232826775,5138008103359584007845125787071622338708495560229304936056027233653314665566731158308530939680723409557364122,354245183993957794326849152608494525852,180789044280397931634582743388680101278,24014897915335315691232747059420577,24014917721167018437698118224190882,181245382982185712283525437601411127642498677513635,112497825749082582939114514309575551379641922108550738769092007,348267877318712142683245419468543040937,212690516010925636152086164764332400042,47489407342369670171249490091539455781507423507083182270669448663978745263,32689002921395632641715080909346901385372881898038893614646134302807530930,351586159847331051444157930458828610995,289791500574969112473224703885473127861,571203541923962552343228888163022754424622655586585847776430696689170300816714941178237333324914980134326,627198254804636719707656956429641398768126899442053825202151717264621104412616259069726189259312941079992,346274602856122751956330644648507907513,180786691055417244786286724494137728442,359053624936848659371367869,41468604950067456089538,455767690506018993347861957,2703702151933648721566110948806,220660610242190476886619678899851107783,24015403004542750683273349849849288,26611551472500956462171267321208265,214361797395639743318039838968391897104289796735811678775939590596160949324821445363211727,196739779833645886687998519554443845074,2931567749135250637747737107923,233962301564917944548451073376585031124,3723874771756449886640411516374,22068687851210498055109441380163034,206045106109543777467506034965490146779,36997412994932974555168432090947036,364510647879031654425773388196776118427186288247434791665701232207163108732747260699741775609872854033044628750573022,181245383063859461870531700954049100557894309813727,233962301564951795799818071074105236961,30506011848043777960050183677713890,44495928696170856253146165551364272268943638702079440935737581824808221987962676098487254612151370178802720284133,2429059043897729396221694864454509611346026758358024663268799519779608105706927948522556322710072912468264283550771393384326061202921,30506011845625926320820924791430634,40242836246231619959596413208763884,249905249039367588420165059879319674349,22124778550444591446594293426587290517248581104,36348613544294975410161736666750450,571203541723624121727982473249112505686000075279493495985027952373939702812329216013613106308893062045171,204715715923878001794837172006498737652,37484250253795317373500194782682613,2901971892952276043554826052449351789288950,2901971893439053865579837921443282954591735,30506011840789780536695022758960632,24014927624687332720740317417151994,24015571418791378817263514471898619,1305153123558599692064260925846475610854763935309635068,666178500078632335167611018202683796231010307879183977506366405579046317425726809924055041273725937507490502608526846,3169277634155644630609611988479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 313934412637726506045604572250376859696484172032323010643125991166344362522933032276215500336355992813263414454930828982801143649628850804760146259046740053995381463366762864518468938725362553262770866668350560187749691980552635380835717687667370809880984415329958816383960270449566481870712461329654718626425482790757981498253489576490893258643879005031279187011032516406335204277984429155118452248840462852339489501225401255342184518715514968806687761877443188709891537290874789091479783559543911118643394438297854334421617883760366035922595339094831597543248237040892579947899628061716360923641441168621569083410240053072893256118765934631622137645580580657837966058880632944085073575923446011801017029162607447272978281587988950342957547967900816690871123735873965518278591995158207575676494853303501330846858794161523445779678888111761267432390213306490747716804660557305828889545976346451585239717100049334474375296996878275592511457148631545755982125710275441660216921146391902961228909241266635434115847425365777943942189052453188143095301744161174983799706984851612836382757798451660648319303401167035617095841222487288124302521487224949509735631124545385357570198670872127416087196994540631651073048554690908177911238093339134531727450645902175216910143236558941700282579259662012745546896274276653364622790656758492852910072766067344954975915241940771474082823649350958781753618790131240151131283307362505801637989765949749479104806730467743119280490027540503752581104082546928704868470049338717813135233220768700280116445406164908697134656878071419393207914366339073884980814483756028075875364291313101716963773128034450060000528596654931365118091455893486395739297303213400426445763440337555946864254736587836324168483088249670662259191793240275427012693744459153610113838544718105880586451536459638489619952982229242812653453439253809486806193470892728281085382472026524074354544210682494779766822603742501320961783984393961743729728719561664916147725615323181028958958025081631432480863090862736717994851505307646624328184928592441346737868150688300048377829845713533806189399428980197835116235003036384429649917805280932565708593330167413819917832469346576749326236069162963762486258074893843911501928471006169857658071934605089425694429822716120794642673463150961022863978479806484878229465408428037670316801820719782982251484238017851647443019393542436136155925539920426664316957207696294870357484874455235053817283441589095642617816833963278058549035539658367770492455145897574508660605084333258008602865575392838191543804714606804698274608210249985401430850123555280740361651938527180576932909434080410137362164460117690584589060401662575410298289399643917634362065507459962556213136855365100699580679727413700242132050196376797573396279183996438531326911774463281290667035898722158428289557061369603698945959628743965177974850106928875558210030825638274525532516837906927770169832624456526254270442700290350769892294044270294940738106134514814465977971905784406981799963553392359189178990213880655241061663044856164491735689902807543850810436257433583282797351791129108117698748244337478586157604474536835544798148468069116696207593606114593890111335603690650069581759269448110516721152394950354497004886390350710394458319280255907275077278571553678225559395218977835193838697830540967617167215045949023079098488332852527981133634067377183729249044220807515597737984101820385156205690105929944433828678653577262757001807195218803863708427646665600)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2896650335486922270927977336381814061735425,41378651200962255659681165497802242,1595459957349382108992000183049648198050710214917856771,200727545010123035089319840622810963460,265862394982954168886372903193915432453,25962722349988821341376621411343878,3169277630613869768457377848840,265865153450081387399248813215248293387,34888101777375073651259213396516364,265862475835275876673440246468148993550,372204529363633854591404245344308796943,30505942510100885079679265815666194,354244615838900884223001227105633672723,37484418605178179447921781963791898,146160735418906384914731222037017438289004115533340,12163171762661072547773828258388825762527444209142890667550,28559851265248772599962280142052896,180786691055414826935007816193742741047,42269383506330724898931301593292344,1238660052619079347476487769622009324373154971695079859870397604787473342069912781001622454551560897797697,200727545010051708318298544116743773763,359057019408000589192339024,665273915421659391287133475199304951496194872895042867295451442778024772100186428998328016051484238126681,200732819238884918937041060379077353056,151202217946675418951938922325718015872228390918190490877010165853092200657998925110383209208795471457,27422946905149826026989546490666594,21905774902143333542429148926025316,21905774882800077508576728058011237,23853123972658047252902510973787750,24016086405474351366305971874012777,2931508511770089520916028694122,197402041002726274903511473691285364331,627198254804636719707656956429641398768126899442053825202151761866111500662526533032768449067146358660716,627198254804636719707656956429641398768126899442053825202151761866111500662526533032768413033948608831085,627198254804636719707656956429641398768126899442053825202151761866111500662526526987401445197854353235566,627198254804636719707656956429641398768126899442053825202151271135374946624797587099349333735046803201647,3723874771756449871246443421296,5159845313771883211573554454129,5397655544949697129464526446194,5556111869978225804651614346867,5516497788721093635854842371700,5278660957928441062175480716917,5120204632899912386988392816246,5397713584015876623325587447415,22068687852418981315028874801880698,28559851265248772599960081120140923,3248480405686318590380841639548,1666138785144305195157209197622216601214589,3723874771756197669658719723134,3723877189607836898917606006399,24015571384942783979584009139953280,4575714142308980675212971581057,197398795728060430382278419822793563778,197398795817199366765743537970797977219,627198254804636719707656956429641398768126899442053825202151628061640310127864416097639735274288906870404,76562286963456630823688593314165209810562365654547586084247041243421814045718570188891773579938602629,19960248368332926362122848886070918,19472222525010833725941464854568583,22068687872975737888951016173575817,41657524977319446616675792362226858838780171886218,5431631920919293976214131537031771517205034021249931754850779031348659910639975109678619947772368658913926795,163706025371154781616953599482190788302644208737932,110356576607101797108096330946540970069349691235981,84326752191325508209698702349396889846983407816138115342924081711935443166441546431696096014079020271443743186574,12163081962518817783149456122162540424337363116729341320847,48552154674371923910290,43829788191502278696595,55635704398676391730836,26773830569670458164952863059582615,105262583033126436868710354741890553928132723007791325388054169,5376638963953664962978894973331397905892655536563402108819692115565925840758129505237668366147718010851225833426657582746,1676260545301552901382665167231589933876855180138913435,707647313808942886758588106803519180170626963419207819733783551644,81210194753620531162980160546790155211937850695195662511651787448489352063011038696084962896909541033,43242939167307185580800907216592555,37484250253795317373506799905513133,26286993318060046824709809005239983,5278814491212348181706250034864,5449923915134233733424197428832706162656828398756191168884339315809979740833180076677286618957985519216205498,26773880087272767395863820668870331,26611551472500956498200064340238015,30506011840789337598651277476896449,30505982130226771309921205776719558,43242770778445114142980012639428295,25962752089563983933311912147689161,212690515951490011878973037893922070220,25962722379007763540733579691073229,39593719909542588390183142310387407,627198254804636719707656956429641398768126899442053825202151761866122799911826713926082416916048067534547,42090562382721712192267270447690730198699995629398466036170975094433262961245240895245558756222314974326305169108,37159692092101738279995128829877973,4595523601084369933855957098198,36672854840491326939714692990803671,33752148233809870582060901936766681,233962301564951799341646958827802238685,790699620983616427078350242911137831071007020740183256216358884796896869039235917828818064599859666722529,520872246318556035876081059660764140187873598341947117,102285483758,166631347792662100779071171368931768274433159372529,102286270194,4679299414620748487778153225810670841862327318828400989988760405201398517005275348749720441979108312945368823,24989711416489013764852949767593721,2052702877929124645903210152585007542148860,1481004571746467187767210688394810408148733,4437010450491282843585693622014,30830500683885788332490530710003455,26936278024267008336379222115622656,28559851305147899529856113934049025,4516285765540217175348414258947,5138008103359584007845125787071622338708495560229304936056027233207256199470815498313263439853295865713237764,30830530399284353119661683441016581,30830500683885788332508126117273351,23853292332503390064619897254682377,24015403004543193477223899436588811,36348603698803543262541502466760460,343610791872621557239770770623390916365,627198254804636719707656956429641398768126899442053825202151761866109506820532855658959147395349930417934,3169272794910591327533938548496,307072357471119636837153726988833496849,116933333969616434252208668891460359412122296524564,2700641055169211539279876315016958179712795,30830530399284353119635293014466332,343610791872621556206735088097146543902,329668097535028352202810854116779630368,9991414494102617751018983689755499596302262051,36997412993724048735553802916241190,5890275649404327463653475040730706855289768876676501144641956372526079783230828190418244973694897176596029224,329669233399488593970904145081876881194,359576863403677153798818078271645523755,2700650360008570948939381839642366060175148,1595404420867097256681728889255074673556724579534217008,354247699230681711719838945666519899953,30505982130226771309921205239455538,348930787247542048228223717425398521651,2824675684793820976892539112977789202058177826303750441211468490307652362916679565317992612355467182342439419061557370676,21905774902142890748511584419684149,26611551483382469574447648922148662,329669314667782341738987399898625220407,2911754666534079767403112275769,19180029382980763326010922409612572752151486266,1921986594551649649267268345641602916654911,356909400496916180094762251680888397632,1617090934604280949211939098245918508556101,138253991913213185178547718289151762250,233962301535236399153582381987590578002,1922051727291380289608230757603231918038875,5138008103359584007845125787071622338708495560229304936056027233207277977543109774384033490185744374011371357,45547617064564794703720585886164634302997000341391512885852107404528674646213944524043936767397506567912120491877,8029210258143395572575752797456063657709018985,269067353400716273955172332768570185135063967938226342390868490600177441552692972104032107,1486468365370321746775119793369729260953454,671146738650028851820603191939429442866731040660047352832103840309899915810942880161086588729189519057104388625637233,2357306247030429951114795392884,2357312293725581489278889860983,40567315194272303165123300609859448,40288013329350044786553,627198254804636719707656956429641398768126899442053825202151761920570637075168437911968161719251810492282,2941563158437869562961677033345,30506011845625926320794537317670786,223313615651015902876877165939062667845822002064870352386345804726006767827539901554990979,76562286963456630823688593314165209810562365654547586084247035798903862181064740906176193821155630981,3733735970368301969457898135432,1393966067137469206136686692278718388674441,30506011848043777960028189687062410,290171713678017475651084171,904041075565377921906117698301859367216473538402983820,69726994904505182024089534993413035910161041946193722927315522690801078663351480731008770434928844685,627198254804636719707656956429641398768126899442053825202151628061640309478787683818458813172576591912848,36997254528935653899748888864333718,297767842768886324675622598228019945370,3723878398533656491556548157339,289791500822561956476607513468725763996,350923493178663382704348382329758359454,107677697782156332955455546982673157297491663838976164132888480,47371563053654512607139,350926332983410195683655685715863609253,26044713632156326664020482336890792,117293223019939310667490138593108784160215018872745,904041075565377921905630841241999991822377204750491567,2248360270018290800717692247986,348932491296809660466281005539713425332,1132574708316795968929658889488231364566966,388068877769407265973051320,666178500078623374548003937198142410090001994908911096007671834810084463257613683545080062204394483558381178471948217,2700651025758472939902402098495965078396858,388071239078751689385287612,87771946927969566936386700566473476443323954877146565427071630839741648818716946018359221024408575941,38332820820253027081074075944908687806843318985362903895289804476285495728636921739136085928677912117935379423174,2052652361666616801837239256099342342266825,3773497558581160744200061099979,33055370911570089205477724357362544732665550540441410869619740412449176335949124676915218437920062184691809183177096151801807,26123742508572972949457,7405904520630017695969277921513075927199534462205369262035,27259962848024402206645107352639771706005691717551888567521566350633973874247950507991,223313615651015905748205844157833453432020463069450430833222185904434810468544151543717848,28640545140307069604022170619486172,2341312180296284739086411122333524329668574,180786690877116401986188172019386982368,21054386332405059184725777192904591773205274594,3179084428597937832759425867747,73524821064174516113362475346274931413321849449878716512935910,426754503997075399563649000,1922010519276003447298290273550874313859055,107066489577450831630405440836474270603173593462468647604822001,15578613939272752863787444742397938,3179184781248341435960600043508,5416986618298772909692268710393944966429057189576358726207671168208065817445660919061256385105397156449717520655987089397,28559851261625537006045940329488374,4922357907851473454532463894519,3723878398533908756916214210552,2703893177414832305747809312763,25111423198109535113332885581654124277511383157483258131881982,312386591958315381352991434959846318079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 91400113535414395426683802921933052301899102605589683357266703330301356266016876154754501107948550887583584356528991724820179302355505263685863816056699552569300244509024676576402603667145873456037808496526699909890684271730359000902440204080403275643615460588472947771984493974833590115027090024029417758263823402013828209439020483775649013304601780184781140973654704086046666279917825880479442803270286169357947621013461786104278838686839515259655311109507938236344190795714422011005172141153379855242340298372233222053364575044555944904405108391275167851687358465871706375151010823289091237493438587751620168069038398352330270946094590885402234087320716479625203254637055428878376813559593288440486790529993909722530450002895855112455094845188230073698339932915917901741555464915001571433597070754289238180810874207733902081456317094263046979580124294662164867396731400062677159287883175057408770325073721906664129580702599630843450884414717565144910877943449831614179564957286641269476118588556360271817991336517363018455053388558907577321597292386624521153283444927782014921352954973208389906945608455229880547663538442151699159938427826791330864225540838931184272529476465078782552118483032133567889781038325727334260165908231126531211373434772426947784748854575319972667861211013005785439103400604296451887920585928963953364008844442129633966259108307980300790472528721611824308222336982919304652786463930327724333927856120848522041486505216469031584469558166275457996593457759591165670879432001900098582074085289558310553615206676549314850669058215829584046885184545398073971403819816431966272379826396048196239828247611137934819158681020470839604358369447526035587471838567144026176698091684666690624727545422312597321254800232141263917615720487823288103678664927779616333137339021136885712540116153454762855324354191649153829407018681666114208009054841574683178626108752349166004475664276214113339473496648175195341358007277596406814137414349078545478554054484473394725229458605454556691281562615791847611724369686942461947505301562025015270934801518583287504242593167999511294271999737294205267698228407957944350105536412100477316528897984848136334723078500435197561322016541824917663844594081786220338190004881522976418989304168227224241802062581330475917978272816739590572985461229299152995633704985840432097805548435751535341553290843678507247215851675188588522840064092082164973419997151935191368626165916110889309082882594088178818949329103207160064306562023207277537916980822251638611394677144122326745672516375465029164173122079312518567275692766118799069096081893252058691667602518214114145985587273030311504407418972091206014231374869726397283700060453677405481257645061973875968270095166462168548041489830062693931278089761299851212818354709769298270880371931888831035216009319181390096427575115943533336835600931141208028098786726235574365658975640826498871574208342197574195167812710779096601571531431162960720826227271053112926832493418476170746787578733419643080199907632078765896281381931107249218633054382310249721405518247684418026217969123198576034265159131602519632278653912487964112352464155019902730312587678096297043686577555920523469683176316231179704639681790339354424508921533641825612241512089802837128006255850148158471452952607709848638929573399895501046622606603246244676275866921832162334802736742516302238874207177500015889290298660652056248611153277054309193864074722356608901170466403550981701084913287002268208241798446569919770233194072798080324611636309868587296729348515492592435218098240639728510278252814255953590282515011407431956111884545146154309090330673662264577883907305599702842644733893533439224734929798649195041955519632981744348923914063663983436572816718164692966809823049762227826091041123958994847801555245925825258426738404527573078)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3496174803148203820012922740738,5110318039613247387640019427336,3268295909090913988742438035465,27259962848024402206650044670295735818465298126272541013671067763980752957285064613898,3763488853013203693685460869132,250574081778457597195904783995239505933,28559851261625537006028333647437841,30830530399284352705286530546442258,28559851261625537006028346532831251,25962752089563983933305315077922836,719027789233926692340512089932947614171114364828674456133051315005624973538919454419574998496706291671063,10293792992105164576379236126635362530149341774430922234016962041535112741637014092561837925316028545233952792,12848960464113831284714535611809212740503681601742701699098,63583037880682445071679369822354803458437265530907,110356576607101797107680383093341082296983585300508,107066489577462889866352630024235140246282740528980237018570782,904041079178468957027499746278451503659484231619584031,126832664776049117014041022188395607492857773380738636031897684955509655174057056377348129,2060145019191591904061881327650,2060145019929749903983484870691,5278679097571677947133996212260,5397709956205057776161970888741,148883677931155638797698606565929525286,234620424716309014562779574406723248167,5560011848701757165981516831807206335815063518236268662823743579654379229274163149905288535255309653842698280,81320617685378830001011934280291679086191104122008058737584743623498310359209495018312620821035656137700368556073,25800473008111846123168991139438635,41378651200962255659681159054860332,1125543340671128423985212530465956086749541596939690030,539746387153924150805006531880291308184850249113023757987965149233,36663613475681846271812945831373013539505639246025000904132392460279193651,980554908393378670689491460150,169496124042945989665566130117869510712,43243127347495326209808013375742009,696978715322273208258412663338382350360634,194748884720298308927348689736665649560902680289339,8762912169371864912962428359254077,1747759363501921314341154154637757568360511,696978715322154366013312344543984573587520,2089601579483013497398343162852703047744652114068231850524833816354883,3763488853012987520906568310853,74707121772286075093070506228513773620036721936969762413561748258123330676547783364547176839988026425452338978891,44542469366282470133262180394639436,36541956938209240966662420811063165305217582473293,36541956938209240966662420811506031286971317461070,37484279964356260222626800415055952,343615579006593158382684746884321714257,1676260545301552901382421718863791123481600361447825491,289788985556178259666254369590712344660,128626952999588363535025632936630347485101756391517,32535282878502091715278802390818911,1393966067137429579963218947936612573814880,26936278010966315509361283783073889,36997244631459968714779837960822882,26286993318060046824709805784014947,1053711998972627876073664464152440909164230584576647268,6917854859996735160605312396264012949949658080558933677425294999097001355015252147883118064227622448709869671,8337787506284596308575813738992724638954423193597439484009,200727544861498903604052904536343158891,6037059560827692040396567578030040419500749035983271136561162058603785452863908708398293275861198362072162416,2024940593141232959647944575595607065955576188141477562230969711246128415597066604148139597937,3228691499240032483407235752052,348932491227475346269392866984326144118,30506011845625926320794541882089591,25111423254985698341095803805211146194404319159180538088333433,22068687872975442687037827812204668,28559851265248772635991076624146558,76562286963456630823688593314165209810562365654547586084247041243421570656803327106806521150631420031,105267119076267271097819242177062143271550017509678744703672448,189559041062640119274445094952914350166010560977158115455581386027575884820610894610992271103436192207567974303593733329646624901,285804709201811064316636008327815831686,14318020388172696730525442357800960131483148427,3831672420585703273945420019742591548696688969573855614466540440085778290398535824,3288099321908715335158465962130,200391847895579228148156206311970027683659272361262283020385300126293433464939714237987756506671332135488488352240700753902149781,233962301535236399153582388585734086806,1039013189845394367485637575241002810864579210581545681656744486515472385610071564374574735566,676050796176311207916258460942885682065797999767533499905161329775589521584370338712976705447518227762094221327179987,220665883638958728981813157163832844500,30830500683885788242436133570355413,16950308711590272831140363584301844052973494487,1306812573839656387894855193821739746107612,24015403004543045903271312713064669,196739780002063761798353350045605306592,24015571418791378817272311907098849,45369565804848620440063946222659027323601522130883182153944305388981022864014081636530256548636968024591742677572432836010214,25962752060549764190503218990457064,28502225811452361162832354720013255841776448676074,26936753373896624423361109497651436,26936753373896624423361113792880878,233962301535207383605547890398465106159,4536115777825301100790985171185,248575858724876258672314448851007906034,25963197756447100751516811624718580,34888101785837554388561617619230965,2700651025758472938690081951870983779819766,12163081962518817783158759987986129997195563074266295967993,13070103765463135331502226614322835946057890073998031692027,2700650360008570947729570576312198826991868,26611551472500956498200073198608638,24015403000916268444427422236156159,839282858953676481150449504283830124743098230252663382733088628993,265862394982954168886102676221156925698,26611521761939866039092088924283140,26287161677905389636427190722732293,180786691055414826935007816193742938375,285804709508816567281951479211538981128,343615579333458902830439810956124037386,199442100303346144053378371522581127555758881853050390564735389143735589273709467979063564,354245508532341465924518042068999905549,26936109645075900823669787071521038,26611551472499923282298785941790992,252563705030939839641123597313348870417,690848944202028468894557629864846723872230496662869865162535083552082188518261987744136108190826186449584015475319058,81210194753620531162980160546790236101651281274620147969276083758062245816254886756770388497842413845,10147103151055498014527385926775600347878659838392071361651194638775433175415747239970430745480342972852707612,84326752191325508209727230302328562763342101720064854727268008365515448232802232064333030705768624056747046314269,180786690887019920381739585985157636382,3268310416200443119517873316128,206045106109543777467506041562559914288,26611551483380846044780974320132402,26936278010965872715445920715907379,121319355060043456867103957465123348651404796469556,233962301535236399153420252389999157568,81210194753623017961665415978252341843686995740373251244787672696277544853187511647292057080576451020,108525818942173635042240711001040005466810245816793,81210194753620531163276622674658865279824098747940143545190736557387776014324561287377959214339170803,2177973983284185192088931761632634967269876,2085285915205239137547523715745784141148750167163132102655627356430979007441233245374667424473559570123046443721164472414213261861375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 810021800470329541950381995273158842940628250668997925338201401529987865258508036293920747674618495039854496090885795507747659734056561433173251255391142040789661838767679646499797456578352142570583806437601731532854191767124611975346229695061461226840229334747886368701423873697159991381463936049516338727323994715463296455392680847473383963819426567129177974283660011274236481331014838773417210924986108376546479386873451905279150501257372972767168240251437892395048293599376695390639755193829531015568212150043160787357265486965917477930514536230824517890531799906858628960319193924453012217743260934069033075180512812266996529862133317238606629639366261077232600963268983999802323546380043351314814434361607602655771506048402059383664245474464437099481755146407292147050277822475544538399682466317582458909212500237973760517396532010700639372268830793263542171728593653936720849082063354523382257559217185519651915979995129303458188962986017835424484762322623967785951022501812948970809189534102637551329155778499223711514977132295408053472016298523161130538949937540267119995527810159711520024422420204621322789971560664218566926737494493494917475453785012089819503767358697951765441383448461110871573148235019290506438972893550454071115116621055594207698320722199750387292880777099023746979571742384797722761802071247562633669182445817135723288201169594732708450604446341259681389221930187779448438775498426392131339192588487999639489307158912825961767081302253532615250889195596346771557776928370290755239798932309156811002309053162376935436633549110711351732908374824269653126142872449308699869138727825391491203033175811429329029088901835328782337516147575348526994003343070956482139990514086778446435430941972035955393043335314641418596785968297205629825186566772828332147846973733861862037669605325624801554627677034764786434009723670621306500044962230406593856338985603494891461095579962873399391792521419598352838048289307169768367795064199744589307447817339666926110270233080363512286270357800033165842313349313996117510951405837568050148673737720321038600091788263442133548268425777973517104305983563060798723360428561782598987139920141971679512560610083903864954837280718338173322570995513715207895113042876999050750521971107051284852117612568050341888611216403557235228558408271841203321774835285831954495223628681615454820477333849714850064605290938151170552910527931877147252582973246600065851231082557008440930876248585963953579870614745572232816018759285345417340681840821854376112932609140667741176726553939739709513064788156883333897206945063495927017889470256143286528061794690258339263973224893270529937094000943870946562989531976432303546677338395929285865169992574243354542040589077317928034241735441557416085508397279716841182289836952092248687987799152255503672758514152196437761870836491230206230786677934338036115492891334005721238496023999416816658994425073716310879299377086949952881604467349635033737295008628096399169451363865768178683268351518273380575094918433951637016670376017837827976899567848206169388752697128391048978010820131037238556569201710843250255652524410024580105247740383586663118684381230026202543792571615132713006319680125516840203640650794382468635158721614959238943715712313151195446379853832804743656158780318971406200589871617098109407984606928714001397935504261041165809160496530564162942974)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [200732819238884923659443580849082311276,5516518345920857878089835913862,43242859934308968200162970861478840,233962301535236399153438266788508640185,10348721929557946407712505632402277769360352195,25962682735907564281258820534019012,233962301564946960096503596969291162565,30506011840787566422932642013619143,18032285609952521091110568939706072558046357089444203250317265456965092568979797550062,74707121772283887308291917777879438299211305999736376536850944546119520065932795879905719608384611449128240653296,2989205154129295549692644940396982658409458,2674044787859239593324167930867,16714607140439362303886676357587957,64636571177353518750085048204413742846685406225963057022273085734810883992858785738062286611115399242816895951862,8511596051213470651015365048462023201435573285150809345010126718181627897646154255169461883610105,353595011656118440685056017081438381050,5659251085311665255390384129821143183168088960446178939453198661164500443524182351056525674557944095940454309287296082942,5138008103359584007845125787071622338708495560229304936056023213140991562750422963159911421281999056239961087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1575379261218480091413864478059678561786885721106076464671183072403598108949312395982220327833282449240325539625444451432686213100320387531029839299185543769103036989636827112706162730132998820305352038528317258626921889124245704696068480873129727563222913185127296876524802572775152428550397482684754310916181364600887286788374119772866537143982740625211479375978327522702426835862332159394373341394209294632654635500694143964344315834017831639841269386394311687319637929684040988755010156145820691147357729543565850503292077933205124693212099105719618335934382208414618348537486405527579806030487737971548264239984014221184137366918482820982748766999754069671270165136462293808734130615253092066821805816791488074849630911413016786785253930482021763978101567478283104925990400976293462072215373445260075555421808661834443603897404637407758668866107048542325980461321009256912672246071389735241240448273789941324735721093094034984919061271177022122244519142057402776152966004370964341456081173021054091661680120507578158829352509955208328382940568434126225387703573809118084010437083088776825739900013647658680277346181280200392856944406547159309421403014490600532636581924853958877408655156009664172877981414269950094471931099999711089681984388151178530684408063710570437144499672449879496848227657854356271252550384873914734423896315440709626065434738273998332161489594911311047722743173428746474981488185828931219531715327801030426252278947401840755477413857800067810741847649070591290612625503005983451844650625508199403173108739238260538912931864853962914508854437385977997058380168739675415088896408954106953441374621741285951831521978830053915424634735582978640852586389870078799502992419802672658585207877898599046089772164316611726384101146813243937613994464822425445296269343661568404726346481583266266662638782520587650933456985645210040089415665085113308279477686094953623744996279149778337090208245150508857407883456377774477812092786396523587409280436146186887790745298277864008469638359898464132384169167872012320038812065641877862114134599113886838507188686879369813825907303038165457058688048854738925500194221951033320156348772934635295572001534697890112425250203316499128240716876394392225933814278046382344415966331543351080205744512061935709381185147357249854063658848729559217908716777232824420552214273103756213933740203425130788590257121348992379735240186844362710216125922543911812080781855231145858680645823515848392642376088876597987629330252114209457511414263284712710584954302392598524449527054322684604664780457151256239159801441418892777988714017749312187966018078109991954967643448502103376028992054907082795004055535713771911323358864195645222781995743299955945520104461463007412753420316427639211983873733533074856356737025910429956037319272381011487931880214615239818900909)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [76562286963456630823688593314165209810562365654547586084246981339767449539153816339459672423698375681,69726994851540751573117870477000894066160216351970396662732096774684391561085606885730836905944261634,69726994851540751573117870477000894066160216351955430154322865515216860953898408018442690501946745859,69726994851540751573117870477000894066160216351970396662732096774684391561085607181040891465776079876,8511596051213470651015365048462023201435573285152636311368664157065936051336993860201051265803269,69726994851540751573117870477000894066160216351970396662732096769367236149412991539479508613511357446,69726994851540751573117870477000894066160216351955430154322865519869321238040150821560419475234333703,69726994851540751573117870477000894066160216351970396662732096774684959488366386202379162672926139401,45397310339267269377139742151923321920219124465741067424673369476795830767953190181451879886662250382204120179722,45397310339267269377139742151923321920219124465741067424673369476795830767957178595705022823472115064752136365067,40888108580341509579587856382134685985129866677289051451561982182317996056740482820168285542946429365087455257612,8511596051213470651015365048462023201435573285152636311368664157796182030067114260117031584113677,8511596051213470651015365048462023201435573285152636311368664156984885648339489630420131614139406,8511596051213470651015365048462023201435573285152636311368664156984826224799161907055326853702671,69726994851540751573117870477000894066160216351970396662732096774019777563193148949278933375804089360,69726994851540751573117870477000894066160216351970396662732096780666566579225045462561589549078782993,8511596051213470651015365048462023201435573285152636311368664156984806412920763828997978532717586,8511596051213470651015365048462023201435573285152636311368664156173470408648810781798148520125459,69726994851540751573117870477000894066160216351955430154322860070034376220988115488156236701059097620,69726994851540751573117870477000894066160216351955430154322849181663248748852160448259931672965915669,8511596051213470651015365048462023201435573285150809345010114755129646021524900078879567081743382,69726994851540751573117870477000894066160216351955430154322865515216860953898406690241088397034759191,69726994851540751573117870477000894066160216351970396662732096774019696433554733014395635482692264984,296514674205431699280439246278716307067248996949813622993149373223100866491992299712492075558260175088701291539999058629004207129,42090562382721712192267270447690730198699995629409987179518217890182346398062544159812752187384355583319840236570,8511596051213470651015365048462023201435573285152636311368664156822547136091550465606403206784027,627198254804636719707656956429641398768126899442053840168659680426540062443084168816014007591033152578588,291109219548633835284539119042539774522744557268190833377319777016343459293887799198163487384024109770120103007417019163784356894,69726994851540751573117870477000894066160216351955430154322865514552246956003530902149955609082045471,8511596051213470651015365048462023201435573285150809345010126719155163746744364721213066478461984,45397310339267269377139742151923321920219124465741067424673354510287421569366147030666457795625175877540693255201,45397310339271097566746025144823560287668906256296700242260772205422333103882482607318477026986893390195483321378,69726994851540751573117870477000894066160216351970396662732096774684391561085605557529234801032274979,844453494795883728131728857644780493745926512673814845053958623220027873947559780517959124438378237502501,48102831394622725255664340775471432991495840928961219353075307857384351551137598160378224016549060668496862618662,23139531379716811434868786004994427510499336056788330331111683439940518048800072989606065551870437044201622608020758448940071,8511596051213470651015365048462023201435573285152270935959331431336404942005589355846821396718632,656327998529500117551134640299242908434162052803149671486778552948775126339980750021034412534360401332662554337584169,8511596051213470651015365048462023201435573285151540185140665979877313003109545497379192623440938,69726994851540751573117870477000894066160216351970396662732096774684310431447192279049141116939117611,69726994851540751573117870477000894066160216351970396662732096772690549567408231748173524211417064492,69726994851540751573117870477000894066160216351970396662732096772690468437769817141491828422411920429,26936278010965872715395334322431022,69726994851540751573117870477000894066160216351970396662732096785983397452538171121899388700677219375,200727545010089185166370624409654502450,81757177277072145103562739208472831032,220660853759869619860446327804526994489,76562286963456630823688593314165209810562365654547586084247041243420921580071047925884419439121769532,656327998529500117551134640299242908434162052803149671486778552948775126562999093700781474650120573502038886146221156,30506011845625926194667358667449445,656327998529500117551134640299242908434162052803149679714703564497371524764897109208572299973558258595956741783004263,69726994851540751573117870477663542598583522997340297185948801249663326316407080216162018920220435560,194748527886597060954438363504550474099199276328042,2923872924840597328651607569360796778833004,220665883797433188340466011341791077486,329669233399480131637884917059992167659,8511596051213470651015365048462023201435573285152270935959331431336404942005589517996201875711214,28502225811452361162832354720013255848373518443759,56520466719972882379940306206925677849107133352490038673758911599053132196549472140357402592275617388421292598513,8511596051213470651015365048462023201435573285152636311368664158445238946843038467028732092720380,1125563068936154430283264480819039556434881871089444124,126832664776049117014041022191007028940337597562634964274409554660499504204768617936561449,1595382863628683746732840535666752228087485845148378410,8511596051213470651015365048542912914866152709636266969349995092578253693449280491120868672513323,36997412993724048609446432386327852,329669314529129430709013854405904573741,455775512447950191251793198,627198254804636719707656956429641398768126899442053825202151761866111500662526533032768413033948340397361,546372598263754740853189780867413812651339093398211302974371767603,45397310339267269377139742151923321920219124465741067424673354510287510854008727525904315209896421696691945710905,1005715116232685631291864701845708481797648226552930108141384246365520815189307587722729204940898549474629,23418227116108110272189457388782311002565879117,8238818232178160691560363225841330891777612393571808953861170665570971252816695439573372625956998938695411026,8511596051213470651015365048462023201435573285152636311368664157065936051335370384581983123645780,4446988934242293590981405943130,13070465937260879027892581157641762975889310898010686858591,1829385139413144554590385295968101052598008320496104311893832825882313907095172320070134244706,1829385139413144554586851507449111263763117676886024647572643512691652701757846510112144991702,8238818232178327577777719823134575779223699536070032273650589923427747341258144016215783769429437469960545759,122767958524497757726309682732351657288660174324917245618116535502116932852828360947515283555364218344,14986323062072480191199913216084851158999150919902184651633760150851913942390860334139232158328312,67492398958007320174220459193281580442399525175294724615308651023531845366528521367146797575917505445858488985087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 189679356397032428354189653755943785792087089815053292270344462086564883429718581640241450727857837670977658636598850478191180228056127065568796178042724291869288548627268097515468429524583348759846564060301152030208232783051469494834599775309004073182438823096083432410493385371207020941431920791566851657872855196325121415573311332889324917914152129046318466736643118679930524394829940721969430042639464857577872044232026865733060352272890967255528969887288653109644401678500334968006847973915962206096836873847001494898444226348330807675737726795229997207491302003204498763918262550469094866841824817383959584354371077911102289998504256397872174342863070088508407449301945909040301505061079791586386652969811333195473856044554664570015557032401271040572623611580805955537090319225670309031085271273537850539263928260849045209890600275188914585693219084050694248684131422913255140467248818181383175863158278260016055288444570568248686884404965666811861512728528999913625584599965460733238097657854470552354725950094785640282363107159724011505288574402428157613628736654703660357150189048948317985677170530617953796788695557320953986002696605405168999410989773363509302533149668583635738226100902837132607764981742635018707546707385596717218129082526672899741182930975316914591612659219527304892202796947086896546749570975644936814774279121583053009249546136949541732423198186507285254812094826707261468516890493622703209417940449867833577824501586539155488020908075905679043727879109684481055047252987697214223987855140069039693348138122047363163662337976221799605345802426473064241038167816822288420903894130805316093303229397660604352046202726768144622323713913450917611752590445972662933971863412162884872813681037485036236426533467166666118804505002812311596023138815058755607301154287554421359626896377349805585287115656983649736028185748426284228321990929824378189900988567265438695855084926413660047674573359069572659272553552785621006816250312928738692541472646399773469248660818115139582190036804199575365114678001932318797186389924709620336328089886855315978057610801387985587722727801217027156311604698421328671632484305051194074290578891534861323516076362151074739112625457045283461325376163077353152582529396239268711252585457724395134141056236516317674283219807172199512718515872378384286483597925679536451780095512829978919302913207604489839386307006389948849586814582137438265723357677351643642916352066187920120544721125552724078893984359658616527646267348257760918517741839848571100264388672928885237381116903559683426737653000314454289611130166221335321387375220036596544096054215650317695880779856830248851428752228183367062974854824628752172511970517975446643448568166887964548064403346258618296648480527256267897300528678656559931471770691453520767760452189528694252044894373971741284565498243492414949629367156920421600856069457008363827885726983043631557643847228144874366024312015409380247569918143428581795680122296079432755449060748406318495756553616507377558220071792966863036417791782202742111452603343899403311106615977602233587442918229381310569855567375668446760413044035975896992415647659620797)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2052652364263082182445058595743188119561790,83086567452888800942807197020423890502,8511596051213470702906504620895590300558085258623580427106683262084311624230992833613514718422621,52096037247538046281335,1219679016040707383843159243337280572008059,223313615651018622386090271905409089814833700791751055611894960045364809893909446508258962,3763488853013401896058120709779,3723874771756197669667310642836,14986722323114591720028596694042803263386908744202093620891298926932768639340682893249429616305858,223313615651018622386252031585411993653601702882273173395936782911900053328796068169754323,200602340649638467309850074452056441200032125429475,15482503024420058229253054466356885680280489914640946781237486189667712360092679644904,6875405180548517733584482339109501175610989944087464927167330310170460,223313615651018622386157671772076966414320368329468604688579052906421161325112205533882332,122767958524497757726057702862024961153648069882166700630707743948917057319009398287199460198277294065,2490030698250065412109952107149464292271569174203228467045259110225768361068878807428945090388694184667487469966235182647941271758847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1847337163792276547591733486600089508284042733522111508820739908133624130498248045129910582148580414036988668122160044641392659388719579939233094703863795458517197807818364813903638559147858742600230229985116404080321330313401943761019280120130279006425521606511185930807491503558909622166220596144515720518925526712070591837045446935710958084920592674491650707512188053975972465390701710219995671622125349573160746553486128042664377278157597584235420227916435645605630082189224260128850020142309055027723086052730646689518536066114534638116464397254316165413464055176549249513759614195280853566848670900395103636349061322645260597887080945873432121880474693332453640362361696671260105310125451312568081853426507672476570024319473984167349137465982297189079725268501614448482645443623813243881886183347307675026405292350663332099173459860190304234688368776128694018636375919989776190484547083333969164603557072444741741386518806716701781063342494471190824692840211505377761156142899859581724130431578053802285970373632318353019524414734591265421801723031429269532743691483498267753209654445793389576391284196462446766990665315231794388618420871227092753715803321266629604345989674158733916460184440823960667530293226532657753949185255159257821261289426793276637139514193335239712017961708214414300575164096402156110082623944368574454746276315091147313884573102191762662071571575706813974720518873833506509672564337275686685022760958429360343384937047740732972544448967456061498337546283573431761481973632749514121556796722546918645483324996653991956641362012680402896201984238514471387247923474524554500683079449197340914869825978391990108118766091020136018065424459729324500646960875245185554008892184994413820506163942656674324874382525678583984871641212225036223916428122343002832104198152234289613068233265059665231594688195704185392378417210697186198152044655756253059183110111684711441986570119813967717837993120991731501336499284442027914991489865784403384712796243109177068328647450387935904638114508457947523382136636809844142134234162545037327347906341404501306604396528713540199000075964303300634196177077800456232916522641049290052689602280205023215967359255095801225146482732224108241744221798857922144366924335156228319294149358019082635763778923899558513629235237796587160402260482204977944041326854943756306945501405650592888858246610119919926163598486057656791937807457983115664133922272552287334409579516567117084161497067319932175208180045128459982389782113830965189336237284223799494637876274237241357996569912110314063885006372837026127465751543056577088642910523586111992891875264267835115901070220741116972561070441777890595045154539167821896720293494284416249158858963675871885846365281775479194315114055447261988293353366437006638306914695216250502132153250174573714512863787073800093)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299414620748487778153225810670841862327318829606389696350386660389288997924210147027061050013452114962668,27259962848024734177978012997117787364597789574941865976263374403224887923704537917684,24345959509685808600265914492404493346042081458973679285643847736025617446440137763061,1069691426925276478632840243446,895967623865973224976674957598453060914219625921639814316430604269297985876516254330781905062120157980919,609280296867214286023197418185095280187276999313966206482639559306599237074257314962983297968292281559288,74375036238673618899316091087047763694735961830318140439775336829418852181916176142942297112853981433,128284863252688195496701283749814118650,1108274403790736480047048495516892726640939143751831955310334814003443926575459952175404394747,1747805223165612392653747998189517231204604,5159836853800137316764074813693,4991224191936219431102033249772300535294173178380011163505783269839660952106482525545520198921836754060290302,7339766774710052659008921434868079662876739112468227444037813868096014823289684565209994402099259031792232703,7339766774710052659008921434868075139416834655425060895800370349759881985059887147239170353277177041891993856,7339766774710052659008921434868079662876739115760040027702355447543724169450556156476727234863310154907101441,74375036238673618899316091087047763694735961830318140439775336827422657428724778001911616896688564483,7339766774710052659008425629356575075694040191399310638390081198760843147156569908811477302159789952759605508,7339766774710052659008923316843402154108216203637264471831031674998500060819865374220102164826674008609106181,609280296867214286023197418185095280187276999313966206482639559301154719446950839752978984146795740899590,7339766774710519918403204045713399169543781206998252430004659828564723799797771837824790153353894256177162503,74375036238673618899316091087047763694735961830318140439775336827422657428724778739817408642089593096,4991224191936219431102033249772300535294173178380011163505783269795059461709421279262448762502654013948930313,4575717769086439512511479326986,7339766774710052659008425629356575075141860023990010121581136223396420390826264675528382179285107999256979724,4991224191936219431102033249772300535294173178380011163505783269839660952106482525545520198921836753791854861,74375036238673618899316091087047763694735961830318140439775336827422657428724778739817408643700205838,3723874771756071516092595742991,4991224191936219431102033249772300535294173178380011163520749778114989753020078469258823918816702803354954000,84326752191326328962774301415696405855640455610102620302758487215249624361414849680643487120236194455049493129489,736945747171349126024971628177495168396087528806551652412251227856907403021526293404803171451743976401170,5871927660476406891560588473568290160094707144648586346810950666184613226457226308221396949511898799578130707,285804709201811064169026026941120456980,2069129481395296976457563914099343244437781,200727545010089185018760643022959126806,551688214137298088192030809738545195947935223033876830206715258721404372227338646400162900679233403445553407776106775,9780049302123488747345427279163058067677400875763382149869868766345691555826862982890522504927056372185540888,4460688102808745235149596245723932246663080218,4460688102808745235149595802857950492928092443,3479275611749555806009808925782865945187952925,5541663859773836593889128680654702382839248592009407644613446595494080914795987246814491602770546094738876702,4337865405509380031889015919411945938201425747497092553419042966833027920267102242457000926837362870802738908855055526175,137395427328017941342563295300609867774393012201760,5538208122276341421973871646645008112749100757020982946395627350261267947914961002752233167754410655105709192884714055969,80118163882995619818253740270903675345967047461321981382663397576754776148212219087446711530002072206519126042914,80118163882995619818253740270903675345967047461321982387048774963058047451203308739288247927055873049256903420196,128626952999588363778523494159233509417262179035429,35535793401932841221257216679997531069670966463402201339816126092716181699673614269727656872850774274517359329693657158756646,270789598507585867114298741856839340140728165611075838415352765552413694438787135429619765565544339353882104726232799796655139111,1113222863857240603760935458965804779545032895485962874884923088350228975438273688250666680532485588232492,154207973622649109478481197839203608877,181244044937473800445988390233830422494896011618606,80118163882995619818253740270903675345967047461321981382663397576754642354632722344538562718681879209066838993199,676029001627697357158709508889030094570549958180558011682131153707458047053358773066531852061076598871847298943527216,3065359284055871379528296362861556567109854061060004358449,539746387423667312336533672536162762918607707192265370283100186930,546330414350060317990332125799216692402529003939438540164006258995,23139531379716811434868786004994427510499336056781996515573899661569321877515978346068392468681175806587887434179663131420980,7339766774710052659008921434868079662876739112468026576782281494311572078028141919884679126725036182687820086,1921986594145951935965295767297415696197947,3288119874385482509203531802940,1921983935365441807634401953642822892628286,397747368002151592428153152,25962752094399687247799226938992963,719027789233926692340512089932949049815237628678464033692739025237483509944204347336707795148278736202077,719027789233926692340512089932947614171114364828674471099559233506151875040392749072819204574987184875882,690804753951338563254285719421790494713932817217880067684670471536976876501797228543090123486941002187432178468628866,26936278010966315509361283783240067,45397310339267269377139742151923321920219124465741067424673354510287421569366147679723376989253195844536848460170,36349257348076330877596963707038091,5890275649404794723065164390009304036471013025620961299353097348728497764760243962855542806047322583131597282,719027789233947064195341613488304479055623840702947301542037174823961041589375863565820135540576946858482,166733942978814480357626294023800538841175316802819094452162997093938216495524830737003410369021232246579820466776013898511275113191781280255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3878934932600580799927820566190519255612967675023447990061660878188533536469688347817365179966684836149434383422089308172886082452862597160838327666672517929179003340601701498075305082196399897069965263186201550563782936185043737644820833403840093207719102009837495193284532741960321097688705525219294388139717589769241546253424444871927248706957215721370097073413414849871843189466984332673707396797064640509761640296822144105032176565549495812321215528843313576416885167346465896281270910217879282581320432917401758238928777409493887939137927798147857131794130284072556668225590487799906580070869931375659829379875476897721162874969503602822473482399290182033472686725565547554119142543983816810014447295898689422018599232198313979671437932394678908578948049226266393576353358548800026743748070540321658780580661976260291851560830814878378422483842659471350023792503237915869850864200170548196869611545893695345203547102957140044606603156375402214407660728722505785929107325022065802282299189439069268487918368154268044921899954764412988990012599918906781357395650364196548826480315461666314443082320519154193164917516274648807237079500807772645821663931644709659654998668854079649643292412360618779301794734570860103551620938768444852494345595129924430899499162212226321825441729645956458221827700899212366600066006917364190081550216518350582650570450994942803265191398161763709895209568801802719108333031833975612348841503699358509355778519634096255579550807789799356937140692376436026294426331077885218685362824644022903113647258455085267708343723069053434032074806050721793107837235948939532109271063478284011988726375023535963245963545705165590346693342282477334840600559038972500845208962068578982926010154050065418928775183655553829176916332130073486552321215706616223612753316387703283598730729426340988816121083923724375735294178612286170653346988572801322886677920060411578910870337412952598738295884899282368156916072909062619466904921080340343836630658840169690342064250978707479639912748463929708869691422759331640926202672593676469409733268773301563662142396886252374126182197668641307335629661502915496054379296736098269886591460710296818316398363688970747395687094760145122000792609909695258100814128139365173651575737764810063514811471847508727935898804174681269206202840323150859676830019204922831306458502930961064272899296767203454260030000670525478328446033064174028720635020044765593310791960454389207774979145761204137033110631228143553943310788258529023030962678708210409344055659987285953355794517003697405184983956379660284493160071227267635388684369576258664186950102711049598849607450699087038724367117916506903629747674725931949807831350791010255108265728777919277639582510505681968458095980919227235743245368981086757945726282709821848345531204031836007942415139859239737709082535217036196235446743249128740056789482778237809973812002661215491474896037607131748930398026702691750428048627717562783333493521577840025645267329171810722942196143758136842802986923616190188517047835348340680204438330037512938882966070375303198030032465371435893680)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [233962301564951795799709971500988640018,19489287279121817894300165369823711738028162218733307891256124764269270782883703925622,7339766774710052659008425629356575075141860032216930306420569312817938067828389264466115681330338768686787448,573444380992369418655492769160491203353274299678703468433665745326255548704325638840953734221853458803577,69726994851540752787493453781109956311773189605365364423197253845997188829528800543623773807209196410,69726994851540752787530509963542988993907062560513105694833140552105459410972146645293431194157951867,60127387775379220124248336534602676818873247360576855439151061964267426377697840363173110844584474260615911811964,573444380992369418655492717279302845155453020481675646298820407100576716210950730818048262051338630835069,571203541823821846835571347020938022661687807049534297451957020407724920852741805627809556857357999385470,70000534789107595050719330362224525812324686517879235172647175375995224636444710202474904627080964991,573444380992459049732303178492739370151708077368890120710581018405769804883287932799504668494706342210432,8511596058176178463940782671770429148542565788085768358014877676375217528480837873775864520485761,1110983119115099470177266511051725519420586951979271529117338103101455799477313433905690498432001462348674,69726994908579253976602896169609273776460814448955568453977107347370682635724300926770854921154702211,69726994851540752787493453780999528370224540584766408329400821438757971085974074358741173419628407684,70000534789107595050719325839758607628952696908231369833554369301071755096188534520458631643459070853,233962301564951795799511799911164980102,28559851261621994870869425868549000,69726994851540751573117870477000894066160216351955430154322865519869321238040149493232694590523419529,8141604117561607718981902222044377779804857186485392223114,5138008103359584007845125787071622338708495560229304936056027233207185420073881945220405121609169308120886187,135891462873198315888786066768286716253055773374751327134957933767903763668546790672840920972159724498,397742645635668722782940118,10981347369720773786696581984099258964698922129498293721209700148230020199089469209856213593992190,89959197652752578860618413184672820771172357574779798655032332159486045754139015501889462367416331263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1478512373014027450837156954263733168940396755345585055442096212837698497555456491233290710899843887575661113299147394036186109804023161336388543564418138122295598820783162826597971168324146101067382468264887682752870873238324121548617346501662199914369162179275420334601816214186225460067486623005319747336995476335991620285474897358950218223535512439269625042870050192510385606328003086468474995149731410360184796685636313565755077257541361847076762429030875956796822295692262199246291803267419179563696731371434079254053410409049706580179101974394257111413671758045659456360349257324398955858408873442473100422792834828792308034254834867286995870376710146384735432167539230722839491601636025130068621431901341017068636167506474998171246265903085302493559789408040845762734239620742457522178752566849034400397277083331740717207936754437165805058916611987158618824757971975408757468811090145598134557712241994244000579288102239783879875066471520776279717420371939799424903907886371836477017249550132478343743659849159774822746351613750952102537881173106296880645146501966740909974265365776263115967072921650656939698574848866276820469191402282968831244139149637133069951275493965858420562510752058866195741842280968440476415514831626590899098948899003207110662764642646206239478430454467265971846653924653542836833505226864852397721714166863520526481464691057148627562713554989766559571836740440167756391986056867948055382458466139388233272177654203989873541741664232924042708954489707677217209908867902273382075272992745829693013828929643721104611043802950319384304837782742071921341206064022979747564243686746003743886325839202151742212906235202693018386015098887706623522569532436376227571031308914499315018390065704812710915115754576672817801946134863441146114204298959921994459727275456360250402911370606616502996537711808077353849258643744891639061875730210376413620553471216762266942850443389131382963919562282479994179116279767731471109645991824300942663259996733164915894227273077329743164245080586933416601297648849151637734839519130256000191433231517626923403550052664542084156619072070741924595460702147579337152513232517876316670366800485948642367953695477094614774772147461880389576897008690208170353966429090508349687615370178463417143410584770124076521815302168808095990456151939814972498154143524590244778953766023572437620723982868008677151044538960397424423347345934718524828013362735693340729197780195476359772184596644919824245424471732634472938304620193824813433092529362158653868204487309184683415348576273799245240749295947609806928447035526522175243503985087402057364337542044202440206846941799484377832801458167510601073605831906978471140680458252637952618774902584486473047496460823470637463585539058055717160161764600337600651041593036804045077859646402459271285418276595482842476945601955226899502184061020761045376942186039393588997614079578325601165852128064352658042915581)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203542558136666567633758108832643614090701655028684751518762378647579543974135634720948669329723993096,28559851261625537006045940597926980,69726994851540751573117870477000894066160216351970396662732096774684310431447190950721416232765074530,233962301564951795799764034488533232826,571203541823821836886981594947591324189984492355341489461101827525296608317371152378675412500436631006400,83086567452888799319421660939945422017,1039013189845394366579024053788729581079245599233105627335963153225367840878679508453404290254,1110983119115099467690468033348190789213837348194912690928959263460138646371965925944916331444469766401256,895967623865973224976674979842294880722258191636377530682344832222873990101331987315287052979470726180225,9780049302123488747345427279163046306880743098305905930500903024818392359505628379633375799564205467950493058,69726994851540751573117870477000934509371628147786868622647576282764671304275574820660290639466966403,571203541823821836886981594947591324189984492355341489461101827525296608317618745224301838378986448727428,571203541823821836886981594947591324189984492355341489461101827525296608317598938183673272294588062739845,571203541823821836886981594947591324189984492355341489461101827508960396006013406861865438436375612468614,8511596051213470651015365048462023201435573285150809345010121401837562130405223694853942991236487,1158017758700776317609770776924362692682956882286714843745065482766069519563317197348707432493819122265480,1184894695606909968136460084291184024020416628253530638163865351977635022017479128693277962413078407654793,4679299414620748487778153225810669032610932985763249427398533314506926297203275894675266633199461083499310474,146827716497110888894155227360318796172532933621992035604424862063376111073738429354860035120497274251,144640465772327876969782725133201174807179764191098823167999091456966158074539053431636521943474220428,143546840409936371007596474019642364124503179475652216949786206153761181574939365470024765354962693517,145734091134719382931968976246759985489856348906545429386211976760171134574138741393248278531985747342,141359589685153359083223971792524742759150010044759004513360435547351228575739989546801252177939639695,142453215047544865045410222906083553441826594760205610731573320850556205075339677508413008766451166608,145460684794121506441422413468370282819187202727698748358706894768100799507651652863772007242603277713,571203541823821836886981594947591545072830829137649446760298910911932314471591167426155603089096171433362,571203541823821836886981594947591324189984492355292452597680624551242518847572283757918510705550146252179,571203541823821836886981594947591324189984492757272180908995070716096033042452291768150350373400178961812,69726994851540751573117870477000894066160216351970396662732151235151573899583722398904388105715953045,145734091134719382931968976246759985489856348906545429386211976778780651103014328049656655623103819158,656327998529500117551134640299242908434162052803149671486778822700915027934464393612497767680649595511757671535586711,571203541823821836886981594947591324189984492355341489461101827519852090446863922768259278575679771356568,126832664776049117014041022188395607492857773380738636031897684941001954880741560989887897,1191613929833443380768132411132889356854781564745357186411834501180768422549157624050902245059090972781978,126832664776049117014041022188395607492857773380738636031897684941001954790665170395966875,1039013189845394366579024053767336816581490879535456932179605442681134936902888660342063345052,661253249304049427452669520311760860159797020211957852320272359400398658910139425023897008921007815979489032059071901,143546840409936371007596474019642364124503179475667187476834345487492090633352198930951433212708105630,21073691100040982951937833758237626410370277639408785636346488602061410475815750401134360419230288943230971438315508185804191,56520008011284143544420239234364416896705661487082104992943590378976217369109699469158792386049206591353794964896,145460684794121506441422413468370282822478613625904055119528759997287628808064144237915661268146040225,38332820804573171611878631225840993302645579459575423765011646589185772621600950857169529591316913699546762161570,38332820804573171611878631225840993302645579459575423765109726305262691145866787985120742567802357523738337062307,571203541823821836886981594947591655500772377786670042723237354090663670705199562149453549977041998294436,2824649826625587333358006104125296326965250983493896059030017048531411358347529663044672155466254707670690148476069719461,38332820804573171611878631225840993302645579459580360881604195748444395228359165120879562258021308815832774716838,145734091134719382931968976246759985489856348906545429386211976760171134574138742426410070645231693223,2824649826625587333358006104125296326965250983494669229872031669914614019628469090514207415393740495842744395936070479272,42724575324255068993268719131148517421751210068907335437662084488403724523622093334622106139496764509644844237978061479456169,9780049302123488747345427279163046306880743098305905930500903024060123463953921952028265904943015799038258602,571203541823821836886981594947591324189984492355341489461101827525297937870162794359544318095800060194219,69726994851540751573117870477000894066160216351961417196672395612140001194986928970025340964463291820,1039013189845394366579024053767336816581490879535010906373305835185245656128814624228530826669,69726994851540751573117870477000894066160216351970396662732096785984614377302511824208902172333682094,126832664776049117014041022188395607492857773380738636031897684941001954790649776964742575,17756431249282410454275196956588169289451562832969211294911976039757601034855613607626089336778160,141359589685153359083223971792524742759150010044759005609620587830675605942692477954013674657810591153,9780049302123488747345427279163046306880743098305905930500905948000072982899709772135326978311431671863422386,4679299414620748487778153225810668127764352961373953096290953022054001674763266459000992886625984352805301683,9780049302123488747345427279163046306880743098305906053106539912482611913659096899884333751970684037822000564,69726994851540751573117870477000934509371628147786868622647576282764184447216924666251735116363705781,69726994851540751573117870477000894066160216523633846867176514694775810414123010691681037337153875382,200602162134785855818984475857304608685577465376183,1356792792903543782571798869502834250867770807954894281559701436756883703542036101360724848056,4679299414620748487778153225810668127764352972895096320958043802559625571164478990746870514817394380506246585,69726994851540751573117870477000894066160216351970396662732096785983478592080106042864111292222909885,200601448510939502433524453250623839717840969444799,145734091134719382931968976246760160739383114513209196178166102863543568780795815638109414513231113664,69726994851540751573117870477000894066160216351970396662732096774684310431447190950847539012564004289,69726994851540751573117870477000894066160216351970398124323045990696389950493822945594643734539120066,199442100303348863562793683674364593328779807644000482958794512021028397472194466144169412,8511596051213470651020793134211957750241821949606531089183094414643126006326292780348302778543561,69726994851540751573117870478436538189424066141532989842523839003330485947062609380305976921289764298,13384332785131797629381935146487454985125671562243965458295125465369024413826672966742053700611547,898207368608151029185107472378423156461289216019242250365345243421316030994354257187042341467896376569317,13384332785131797629398219513558512522334047732041511136487141507290878339642248188523037981781503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 423795384417458426366443638541434809307837083471370951413663493006304853648822321097624853492171459610028686821432016162820907431120778260999809137826321736732965849012476127610630654516791279482556986870111421787363718746618625732389039523186625579152616211915429007464294528278593490402453023648041928350761884031652439562660774062073142015826627735949062242145655571357354768471200456364410943537620929059875917243859158123443139359786687781032972109137242463883588292007809557966239494211581387131356264844502302256974014876225878117532240643444565078535270218579356611452453399872984090239698999902950566835089415658804428709010872919057718902526619264360173923990978795125981713838432599360438181524682571606232559191861801983648028007897352400334043529777390709195252872610972054797611879405823244269804790298704980506160814159130241504659574965166212391848072425124178068420946692098730712978486670978414855866689902542841087922516609549651351836794682163448164539877601185487125110155340943126121124428107411574687233091727198659601812260560734810348923565763068407241796760422250746982551871765611004292724376058590221404348479223484886547842742486697088168632605592767323520052969804469283494901457280398245083968859455088251951437940096389726309061248007675018156540138736771421909058470600120226854916106365039758632598203326923009997059679010847076737081831840885442632418303677836195931519428165804512425309603021260461376805245488921180360380470060658550505687356558597148578405729100567435277065093976894873650619450713528493163555737069309194685104996863488771953667124977023261124987573194592466039683728936622424180197187983610216711106763580895198495524920001761465338951896655847195648695285078055973577629892218826353834568912398435500154548878619511786012305811591034634612105436106709337220500940202949873285620757829462887521970555020726040378524566620275994164867234558354596305797675049748549887080358588784328375794535143700723191088509061879224035279355092067429878475383243525694410930611095732750169152133466659346562386385243729228301873611419886249847059010224676231175722079312101107128914879186068776759462286533061036843543975977506711063993460304610849271592423187267400775575446194593340906832578027195935285882869114977419112244578425620315510024955524511504589025591403172399396661920931598614789702694134908399220424483230326293466816577034950437420547338700276234027041928202642527438117679274472093025756431910366827922550331493245666035602701551121625053253669598494149371149702729447556909394091522016987771015549104423756288892187623178050878680582844586066066582868137328001836028760032218108128457283123864535280560931705801012916397780747607243888228072128413829465037903938678960380989373848461494802810795213022475556094355127536198812876762424062647169587631571936096935955081117099552961314738286795145120283823832671434637856181381505273384794295013739024633266007790349467587687083017444685333724779521352808131208783289730238974314381312843347078138984910672111977065215220108927058684449223639527750689917814317048421905065821840320853659241676041944993788146678078396233908489540)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8511596051213470651015365048462023201435573285152636311368664158445139904383684099522180088442372,44997404164303305083321460570770432514618328326669479685762565,1039013189845394384673967694931000168037131890185933255373248748118577840683654332362405293574,69726994851540751573117870477000894066160216351970396662732156679669444634599137812898107013738901045,9853441257835171035716973547812713088986233177959290926460509886986791410781034539775991635380162785567682102,69726994941178792305619355237894569354860616973337941910299773998101889780395493116243871709131812693,24345959509686140571598820136882509004634179316363656694385655788616531495896725172125,36997412993724048609442018233659294,3349190266029449734856496159910888471868927386657317569469205992329053208291301440504793870465775768566942725245887426480,38332820804573171611878631225840993302645579459590233708031812630336664161987133373365557106032999955307255934901,641556004277703102630501904317677494118190547252429911490497419768806676853208754886133535153255633254778772234809272,9101173711790894859692167258639501450312565214496293500711941344320634294586651809988463284487170849773826003,69726994851540751573117870477000894066160216351970396662732096774684959488366386202217013292447150036,9112358713289977464600937991120016083687729000734463661202078967276598034851288773504340364210166,1112348475743405452221794188369142588340787231534968708642831905185131596051182711607537020919,330042799737249488999395321,2703812179384918178371810537467,5009572180864140003195418232944618212574445514522366423906325984756303908539237598710319796124652004851167231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4924934337723665839488087220388211729450911091184612663604238251751211704090370720283753752730288052337253348766613845723063176843037567988714965576876532738096054677704424005223995313696884572983761068811845270550702303375179077397836877541933916006470363991556053459030853827827715018495299890858570278483159613822428798408576973761480244676704844489032056808912338293666256520283959409758210957347927507114359121618509964957094608435316990590210937070631625010423441099439183479682820895346089571816490895437533687545848226770953605363986722490612374841462817868056923246747873797493267211928218415152139775318625991777153896750407323943664542569173476287652752775877179729091299471152315929007705677366388251673571884093502390611053743831676840241435482216338221966309464665111388857618454838506480068796684844823817624774510820763875353045148160910200051375223984543841871280889327113087052500956338601922615556601624312238380797291887815168190233296474773293992714608909781416326921303934785466315533444028925866360807754626362574117420656414397139159148174293850378939609834144583823301678680868137169543803963737938196130366667761178862753659633710214147483913469157765957611875455774729598596025218901721896384222532420915285735643838565757758831913151766854821406190951386100693628126947705462583441522655244205192384582132307179495364760572729717356452195900240379711461072984741698413100442230981782433639386211298893656537956552903140753577029148191357148441393028434927037535629909501360206730472340352910056437342644177033745643264740488751260965713910349882634988209731158228814908476959127827259186407060760379624745150591978752156253587495775888914676262165960529116966076399784266238943284939477579633521617278107080962234182454985604122324593372870777088362073595589425410779878846649722302428715426738981147591981934998405807455322032767831368718462598992093400850998491981904208516061827911384383583183807864519817307238580522437047539686137999089113726898932426464252211292299484648364717281339571164924480028989238410872021213752642738205995145507466089484179788380729666338123712478613368355893335303296949377481558358102625187657299020479794048403438368837175209497549959579168618077448158793095338017421457139037252426632943841851082181244758956704794968146162478643162940578752146576709017881978855236608129526359104255132379251851921039582292158944436260644536442023169409938988530962235723223143870335121210127847857196445594115749220953794633605815523608187239223701957299075355952106693064073775954315004773866506430807900890280502763186782680818795123989597384788406067510794912832264250105068979669778727151335321672847171895030752453932444104134603802466605839518137629808428452159306223994987030368875822792399998969536890264563099751810033928487906334871719640970893862304219987555560703767087739682109822117)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [84326752191326328962774301415696405855639903429928627979528990225271733707562139802485080863134834194376221110460,8511596051213470651015365048462023201435573285152270935959331431336385130127191313816073755799742,8511596051213470651015365048462023201435573285152636311368664156984826224799161744905946374713536,4679299414620748487778153225810669937236630152295624194303576603624160708750670173526373200021236308303261983,43963268486477055511342649819844342638138083621198671572449565280026893500650053351919811988203407204224125911000820704457010,9491036359803821493136931730259817774335088811946144929032937638714937907558431208161291777852007264790829840774947256750598746180447917880192905530,433471974672437464364244124563453557596047384794095798232617633964511568684060699530502202531211403133491054374924651,571203541823821854294569901401452327731147129727848077529582057861619806533179385935032146856834817438062,69726994851540753698045371075349665561427027780000356434963883781237404451876178430907753477311672687,571203541823821854294569901396928867826690086561299840086063721728781576735761415110983324774844917199216,571203541823821854294569901401452327731150421540431742071161505570965967404770652667864910907957932306801,8511596051213470651015365048637272728201179948917601299136209484255455945996612312168877904736627,571203541823821853798764389896865145032226060811042429796912722689943673418522987417932207387755784810868,4697656369089490277633256795648918055774108523866749044413093042875334763864210502416485934395462998376427893,571203541823821854294569901396928867867130005557542396557230338004944872575311939526278232237232078565750,571203541823821854296451876723943559208238298764875870747388960346857336713988396042794874271811634311544,529502791084880025600696788230815176190310859822245567546030418725348024850076987466698374245311671158555895822135673,571203542291081248577180746720958994773241659752834044375542526570596314620452000730783401492059202367866,21073691100040983594231686616322227013607468906250996360619008017082348394008179622264969436958680308744280783232235231883643,126832664776049117014041022191007028940337597562634964274409554660499504204784011636224380,676029001627697357158409090890347829753783528665314631550036296120746403655568468535928905114379172634974476612776317,571203541823821853798764389896864592852058651510525620851937358267187343113289704322809332705802282185086,4679299414620748630381116632243641285567529013756115351781902289791475898337010941328598006448209651287830911,74556815046991010690598234182774662488474285029078731263131475336907594780293113416610760471506095151610706637184,571203541823821854294569901401452327731155357250683741376763500743790665840091869098768710194926004056451,571203541823821853798764389896864592852066878430710460285026779784864345237878642056311377936571711992196,571203541823821854294569901401452327731147129526980821997208273418874544990534060619756772633985713025413,69726994851540753698067614917169473599992742517716722349191837357241629267609162936055670827879870854,571203542157582058832184582384845903359347392883296287250110406271905612092598485532583084380977031655815,4679299414620748487778153225907012573984865893019142166855314093807946574147833828214692068601853902126690696,9633265390700124170602334741863712742669762938999136061187334226761854293442690609290810042113451372033716619,24957435293889995081988797768241066386818695773966253695117192369275228677242046774407667785911938731485039528102698409898393,126832664776049120658405737754549674471917812721137089609050513759202801436175785844126125,3349169333111990640641435443291530067467267746310905561930765764239838178306674040174206490911227563368812491650908664240,21073691100040982951937833758237626410370277654237410837336342743001385424672827709709797492811382497377883594193781188047284,571203541823821836886981594947591324189984493359873962471893190312789665724568177603143046803311617487287,247185130998685661700295067344675928205402672329595771439019930925478900986912672030241208,464243218322077031391274319811042791134398323859630618980530892379170050052653371966825677646583237901574274396828091,8511596051213470651015365048462023201435573285150809345010126718343887174475367618561039893901756,135891462873202791797854433108047560832255054329955320919073008175247750385027361704477524940910866882,2024940593141255218867849055301112899114099920901503268096598016212939690575901778877312250328,291097237868835848964945338913739376788212433982339929444802462099904200462588908939020977222574597564278910818316626670804644314,1193919839043642840056389028259205530928182817112535728075116486866309805272580824041822984756643487658473,15482503024420058229253054466356885680280489914640946781237510368774652684405489906154,1113257313189732534803417704876448331406005958255340393238388705574160555290981164831904295726441386062326,135891462873195829272292716224730689345767086467525973422296068948939957685813746461457164434824868351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 504128763023804918587281809474334667023600902648390886595312341191124172332562333152264361170656709421961351352850161840987826307996909422719592740027210109233517501693124314036903219703135119107387658507865237236951316880819092914516055671781935916378272601897718261434147004371286403068826518687130911746388391027596732498066632246650289117376541247162749702241920136244055863746767258795746180236219592741282621203421141561525809081761100998950615897052597562267159160991624236301681435138812060267983524562832322966658824866956842735933093840323728822241693059155883396917777863961659838050521699984426228698207912165875749863844626414972227988014190140893940478946121053589248328188632336821574881666525821938705840172850790455146830717153778742540103437805978902635752343333638975856788857468092625319548649572881231141734912595542444592058732699591454598341868189999204389009441277595098776810198243221827365121296835340101351055692988487429832522124075379386789861446209753521829982692501975235416775395315730213399546077957226213872669340396166057624301790741790128102714924190305226292338310535028959296669780283380225324276214192588958634438801352372318344050792153025977078365014880956632003101744139667202663960217237985866786301775806317476806129548510879807361278901166749410868824269068810845877655584510089462636138947125493729655172403056818232752934033706167435347475913950851846530430822931910151874447287380721592032310441508380045729193531933739117428093373241365976461662003780645119820992602340567861444166456381462957893918698708526491572557570711098761500228033680037344218598087560282324779306994244869060977692581675446468517731431940470331519710625027485576203201957391399324927383216061521013713899006282983236110682019083804034285192195978413894454979600270743018847224429665082872656714990934109043955671911328246385485171722934507719532885733627935950312879599733106301901003126485551355322068684174093813093745090110097461303322125668753782237055382126867873839830108797126215247392771134440208585497806866538437981636877998049360024782784933552791482983567282900871791616996698798952998329536233936255764068778231456469029204427148296306910103331545571392873352173506129548064965755730147126759252123799791386225924202059593916129047193991162086921457699069363205323724161785550666277997454492216219182042249596919090345481891391261047863787606426564844014036429150180159217592789368294127278316830216579966542713471437034760125078741662239836605779399442329644454680804056543644759488753085094486048209399133154244266121045237167119060646267069061149499000939781757379999490312377408437839934236154003916653242423409034615747854583967365170147951239794503678491241078474645244056310722101885233295961717875187120981898856388902659312057023607942009044979815985841675132308671434921154080217238803034356069127208305626052982457522992910936095735777783740580424033928639010321771940916062563860844568181370264109208520043518769318226886370135759814118)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [9358047797620484214206628405668776245708321836781842366900220848633796628253141751561150990625615234333782574,30173966186362995813029237530531014178428908384850750295548786378589109385092877365808,135891462873202792283647675957702610592527346951875321763750308617690946559422729680984713246692979284,2024940593141255218867849055301110287766218214080742847206997304520481244072502028424045507299,670513572756935440783799372440921282776309748688073445,73348019888400260149990,2024940593141299685749625343883193105628609988299635881260441454202746332639790111288497124224,126832664776049117014041022191007028940337597562634964274409594313266978112637277883708289,135891462873195829272500231932238075879516091034163566770036675465184111087608727886600708202699011071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1458525835910709698173854509636058630175685360051379308018410933858380862929650737792174213320967044738165423699305397940656965865654054057440510580864791307242442173750593461839571037480368181670535458830154230162208002253811865779143464370798036702812757957910930365729541308864136317681593046022517550456894604879742680920675827691003011686431877553988862614661932100961111418432831004821231341648759565128282367953894861828068612027425116590685976093859035143806656879535215686169217645547217637316079188903991506287408935356402184221543700672672807729545952948424185421451906812402252362177852721925973557551780014209975510687998513557767279837758727714272613400160424249153964039524556514099837770246303296516620950887420144861295279442061408137156685664528590797230920304552719792112329826799659770369830926124507678539957816210432413388274218415350221550726294379245288123870206016072757819661338274511214394169410938145920220652849733447045097186327289730177495837433310230604294908295690902928753274529490006664969378174681389936878974760596109819989511359791106858950968058009032587888270080830970703359711282455342008700162602205488179648850249574023884360549221907216783778958377883651446183326137943888706422087413477305612021762048556409845621645536108430458428380870418107287401484117899179176789671086369811092701953257992573130513770930290266398491604298583215983186982629294925963019060214727211671013629922729576223824063499053037322709471963866805570348158517057085055518245075238526776055764016396299415883620914946402359824905925846123181522675317055036799022671773587094974359383161002383537998067677184319563833386134125122561666364973857810728799870450970627858378250259942004156300602312333183998090076763274127741411344228382811672894918876860792552554401236970150603325560326944301201385540312556202968247062172925394944299299170707091501990001936644720555929299730155227448258565788521917997545915381753244632063399530853126863766416457724345341856742235176107771079311474288594636697180553219907248007506304100231087558418787798905390319219860169329842716031491389732414590675679529203250646385023885477866709198997072780190404198967448241771964377836880153500889901729876743189509553964322032578832964470164205069450939788713672447976298966993320072075798971954073828512975547561226126546060014865295920454209383028672511680247737825017775246663523438834564928939557272243753385003680455353991146435847388025371621489324763239851527764966934670968467735493684886688036855709064636665371502294172293989845501199489335964030534211037246538811369900014545197570195612760362241927169165905482412963942720850054169748559174039121035385429815328770861720064532910606674680877171104099205862856906718147748940239615292237954193472096524100363254166622252753603050782342266029628088872477525960)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69726994851540752787530509963211462516572253208193639743359290968123407598509593323871051268216697862,38332820804573171611878631225841015536536185395842259905602592754456593660814489593093313984461363420108794475596,233962301257902770176578692055728698581,571203541823821836886981594947591324189984492355292452597680624551242518847572280129665006064601307133142,70000534789114558426235760064521141365960888933517276884213826425778337988975529370622459982400042199,571203542291126069338057037806562150447729349278017309924134735230534918010284509044900920899233990685912,573444380992426461633076873628983132763596265306930956302727708155492910584155128582189213298278403257561,69726994908583730371649803462170600515398243536015559444718291800263900761026101762437832887614158042,64636589534304980389055533562016991550608884665417245661152097695787684665194654441276176744124387540671463011548,70000534789114558061948286587886161051414515157393273892700957972838612815859796867059735445270279389,69726994908581740775139889777157472250785350885359806943509023415031371953604996775261769284332926174,573444380992426462627966180060084633248695234024456723865427955561257260719761775373509254968423372403935,70000534789114558244073495234158729861202403473844625941867987728613725198988390248649221998406382816,69726994908583730068085541590473557050884369432565775872580191302905378496210078837220527711168083169,571203542291117919204555189961199694450504160848106913115037839067579641384018449976131121369075717092578,4679299418448704474562118293947891460618196533025287399230736589151487054982987299099466779997442564962759907,70000534789114558001239883705942932995603004503902195949255720592479705506817120788442200142883435749,69726994908580248805430673989487630543608996129272540267915305417866606919342996541749227567574004966,69726994908579253976662186242427265501181566526521618564669382097878266606097036001094781752636978407,571203542291101620429946080820469231795337476554001721188829633324322267544091566629665746192125525079272,9780049302123488747345427279163046306880743098305906053106539912482709920297844412200848679759412331947341036,145460684794121506441422413468370282819187202727683778197123476659515292012379271121509735207614395630,571203541823821836886981594947591324189984492355218883824579226324951376313875300172052693177635734402288,5144759389552624520812786187207830322032167848293133616686412852637680384609049203509051392198906949671927783871075169524,1039013189845394384673525821408417181282242768408218519426417214908697294486571004382689735932,7890206442548137081189800210668259687241123331232345212657518831296896669116692038437540325312456262657619201,31402730989594918921767727355404065509846485734700166280446718724783756247157567027719474654605709408189320242321012352464130,314022468031063421844509747002089417135272586932882316342101571571260139643255683799337005048282141886556647402353925,1039013189845394366579024053767336816581490879535100120256428952611837580709793033769678124370,839282858953673482879215930280911369681836165805830565356173800818,126832664776049119995838088462655550878181249942542646173744042521280748759458115292870016,189002986885716401848474934482836375124757854924530412390973398240094128632712578111485317,220051063418180739144070534,4679299418448537588337302455370378910216570647355016381642718075821943863054420314154132084846851015401649560,38332820835930419923659181714394062512147127513375464632249386191266584877762438874325556911819535417866778162643,2572472060214930958781012455499307114432845849642871047873416874600120731501047841903537507512458851424304107220616984028,314022468287955439304322776910150907339050808446352210772517944289499342686825680134076691851334701284146565611632108,315254382391960406871012472176279458607252779733081090851519398162483696587464338409115025803766383244770538447549934,3550907604837787266216193184313650519541378935718382148978515386798792088990522941089817517401674382875784479122938508792,38332820835930419923659181714394144037922232493045450240168056213157013578160807575423515525429842079456885323263]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1800214447362399306520630347071104359291682868053892392325068806542390827707615961197166847591140692175146138103687335234997241712867692902828952650893642430343838252260019510925558255418255918915220388468245875616353731062753652900596344899203752491333408206663669196394222015462719221754043463923818952571470608171844671701474481222007077821342221960261468509806043056397814408851519017011974987366773361950910631743633587355455163757197998061517113882040601558323648921433230562550881497689359346553294201261838758896998600742846905662025612695029739201229006689962393645686433368473580511614486561921689380536090442019419321723728884130954620873160852573430739934409292932257401398774633027893379755121449973956020048895087383554194825819991418373916979630060538049182078499570020405773272671941923986294464869069487065269915977487793341478209449102453911046920444293391534599136318647465618445470569524946857747209740746525521542616357595276722116084988891173496961323814228948167158223373473607839156894783952049959604274177297199330419155498331288683780925325942878040701567225869671043325487436113265607255187046568572832743020072948517111129578542932189560940721843675823511433771854824531482421812189543414458298863062288816108446086090595674941026849924042484353865135725118967301845424906254871018637566308801453736458744868011458769617570520599268189294800193356151091395024019180259148509960055282755792863957038837454995748037553909248515631548684830410892030427418854383257888529111328697211915053321238293598163592299754000139491255327475464581448222075706293716735396420592797023675888716925965186916420227949946035111640674436487521093126603665700634023986185877375394107003630364117214617177262582537380874682173499914800924702722845357838621522968946303830433097302831391411091162029160802086755925935415421466804431802063318367975109408486882086484157418057634897711649681852344068103155854034524494682804977759170439544434544201824394779463211057052083906425396257103270952432098605549190568671807854827766963721975133364159588415436070672325957302375705259511647094471591218431639242858095449632542454246651041597744318470105836862091591537911178516586417770221461382180932147905794026316080226122158174425882459234260522982733014361085379904121078113137873439736925464476421292776994294390033455610772169210405772200402109480333038770955612444904496970105318059252346369467431931838033812089815717063371265020240540516097957382706955741352764550520670340874722291738706360954196641957186750464082764848390933169644989826871680105661613428236385127475884864126999703188390745124560238962595436238271197085047191107146121359997047042688723516114452094931419136963827648946229399885658706581992033270537484164635049552638100592874054878358799201355167978809878331365009177616960273249657427022224449980349554251540665711727505183731113916275870348057819013466822803483868151978200988124148862020051273150)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [172635677632756224154812307000551139933224616733489289989794610759839280100335657719857723299711199552437015470955802768537925375,126832664776049117787279257489675138899059374013894501389389171402578534715157780182972251,36541956938209240966414832804239251042351003580262,38332820804573171611878631225840993302645579459575423765109726305262691145866787985120742568835519315851583010664,27436395176853427328056235507207439269383966496049824993090799331913338768659778108976123049748681021361880466090512045160315,36997244631459968714667685356681084,1039013189845394366579024053767336816581490879535010906373306484073795331236488449338296612737,64636571177354338969106850288319693089463966141648467599372062835323453418806411261564783287039893446167426611086,69726994851540751573117870477000894066160216351955430154813596261076062610327674217765041389506246547,103082702001450650406712609795271673013526016257857923490375890836219513452014230605241683547133163414,169713754899688188551265981395007768863720229178760277642148710431348401244393886698954913798238335147153241917525181733325547746880800274350,2824649826625587333358006104125296326965250983493896099474875772787958485575737656170529905606989818780357375099798665140,38332820804573171611878631225840993302645579459580360881604195752099576591161852481703789213991422459084164675510,1012241811094052792515429148498668263612572005225294926997060068165264643658866422527736486810954760626649973770409689262026918597326091403245505,197994322812198354915595257610875539448052813351290927443925273363381415186321449152540240669404490144032324510309369520963403631718291322821,8511596051213470651015365048462023201435573285152636311368664158445387497229310525416125753309126,126832664776049117014041022188395607492857773380738636032060063093925453047789091498866645,69726994908579253976602889837229393610731377222417325791357146621668396233505955018934229488405428182,842234802475528929377930607456539274520721306220556363182609827716462406617698140870606578268293342279640,777481973457734002107088858024733289964977290392535161989180506036889974054211186313571066862955528800906901894153663162924011966241749317302271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 98750597780067527188585003080179395009369170772691148645562913139920347529175842816273166902271552274027232587713771882960680532925239134035736938103021272009491499383490769701477476606986519140753046098541711154376396345019898743328246282786559390689485512338034204929124567748620072794415579888270002082616819022862214089848677747317456266256778492138932592318314169591516230560741754122167856268920704103715820654482534934052145861649916077455438648183896232259443840450335647281111680378652178509701950743553329555928165955320855503380674376611293370746895925136686189229775147531052143001916799684132699509686807642611402861717120836342434733464562413914517433657600041603396791831695178595587985558350696699568763148682487243984578963295618622691666904757317302650616024373485081055086594885590956778990653397866955796280821717406383653184133376006442169317664938099041508805941308069959247655535466195400249438631266546103284324662785759292765620733800986412667604972003895660222136355755434217702108574126852894375584937341451249898951146560211304455031274843106242113423633046500073307432713807347892972205331712199881230510885379489376809899420886601652348612746605406786650184829125754633312422829865408958524663734033076635054674376323151600003694767421583503134731579241460823433680001240511665308742817320376787442294295436876747883284520262458958774957894884724029147964534320006582648225082694285142358699226230172921192975244159883742844281036777034973064047821244187378871221591470375294999146471642436810156833326789404746124954214242571432262632862989840621639662220352372078192158215310448799620933796064510512648514435744953908537964248593749648706187664594992786517258879587698397201404151406121746087093578674050374416449904066046325877599917478984078459718931638943637645746575734908094957259517472809566805159169810354386677607690796760145336357369506152428043356902028863379086241481906119889275302999851344399681917333373616299246154482153260577080338914561706705735927167132512225389751761271585515432820372423090015575255624632526825429435020566811062285102466285523595310627042972981589118409105432076349202825337533626153822954552045215968267041128399447311797265628177431064630820040107061784885144236666319054820565209796643840818155831926305063793965488485132947285589530043348126689622090258906134490893131939584261858277853316670185220250394738997887034681619392648660993670280206621525305602021773310372723953279243751481944011108740779908039829339658231212402884232753867804467401827413162060013754645591099733262803749273125242996212586887724451317697546682258710390910001329255618626170326082786195897133789904444315876803073761692774340997685598698920586236810933809863945344818462887029510410100729433340733754673737353357632842299799227600946679292395972249991461340490358807111805585499487256279770391150577596077375470030484408116)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69726994908579253976469490111213586086240834144790900436895323455563319445888750007870945613704181928,1414231470010660719347914622136178570742126692867625485348669644696794176113541627750957646667520826591192583048515282379427513743554,842213750053705923921171415364212049467804867176580180552550269543742848689270418723870862405167315269942,69726994908579253976454652440197282408139084474927946181761271095794844391721941826393139161092700514,69726994908579253976602882598014974343368787919520908906742290477898137375662205144648061539049388520,636947810143415081065775381440062166503770372221062618482995751135555796467213444222983579370436078857966454165855185603793830970377899313254637124121115134,2107433418841746840119306432180061045427532997533492069544488963504307326629495496612573843617801289753571539582717193710795621513727]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 534252110835309029602213157311780764934873824151051382352590777795160323377816426445923436527104492117339342020479963036874912100623635280147325630540465951992503741511876110420658522348135572907502889748758080756907443507339564679964215181183606260962927776817559779541108808262379661795272836246283081048918631352945724483132102098815924602159728795193098411432503990192726927359673725705894445501814553217980189343779072613167244174836265563444204638057250526191674869366987903871579219706085157604747986290472174968103366518765260652679976850733814019317889590438433594001009271111145809580318557652510847514643761458953225427449017878819389941515128107685092186476395990399621538296458487486961647148219296888506292088111041799805386186410082515136753979692602515918003748667937919255927712701273330854924901655310258602701476499675168708558365382928405066970510645475971881217639946366870158846634898877245306923688631772018684407297550972524682996306890621554486514732043874547983234910910958653075897485788798809937704564534846862012703198544605992593601356680112658804183793342589772813389814775083501231158039849278787686198377657496853923340452390790495541849300560100827677876520282028586187811355415168383433414183747626315380759631001317751283338361969302160771678148894669021766431569626747553236498578403910895942679046920881031008648395752049690023611401618712155662213692941820751258865941436867033482331192354202600712643603574391187328042028520804276712838599303987483131531303264743048571699162785585006871444197158289974841785632104556383861869532481489859734781713356764875667814661843242756537213103553987964755601909272277812761020682097865254196192939655484809382970758372027996749746670650431030192325830193394305128278995745589488400059441874108541504510655463805862395162453050064562364934585659005445802635150128847620734142269492674483810831884991403961281996999295472529531896345554329360208737545778098840030294363849545432850595817966249197010567147947542197288622316876063285024777925016910697374278488034809039288743512902480045593824689907512335791129619385788375544648051771101445608774479650364543018146087645487420891777178906390782110252880771639820493744596940072768443994759577942347170173537769076476386801669843057345853470695366249392841247258324614575105823904166044532583763250231729990686410973540024709463895902435399070197613991302588115552532758644759988593301856437095805285640478797324837929420005673498086050040618164272975117376824030073158618207363738911560203697241331835911433841156446915566110320818282477713919628154665666201817140895745620629368561068951616339077488161745884984265547966771742803132838864616709894962113479160409740759766981317547957425465845194584963396996086578619097958810554717974355809)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664879801548479835496328081887765873007616290637190649434140604339607790183359036045,126832664776049120658405737754549674471917812721137089609050503825459341662767857283480252,571203541823821850813125024980757965231966165818703813832671015637334754126924689630083919914429797481325,38332820833690675181399883630427276203673383278918322059633744537341146122984413140937193266310284224900685216657,2572472058110471627914122474134723505924242850784730595459815276998453806171554040279547436968166611626200704065743207352,571203541823821853797064406383293065875192367685537371781235745308375290177760761579924059326468457610202,4679299414620748487778153225810668127764352961373953096341840683928471193498499059835243156413674724832426971,38332820804573171611878631225840993302645579459580360881604195748445064332394853369634431832926577184871932869606,1414231471415434976573617919097604212370447285073190562443108689357376660593810568443586235071854007466861362642236171427869473487868,24169062447959855574475934467355103160501943230100677980456419518353011911835084160457099847583879706962162952949148829708623156850310143]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18881385701012104125152210631679120494669346799747180452922171218387318869420498861607608160424745894085175516960356984676633552880992562647252628241368303368242963212646600291489494637350031498666119316424304881299311245734885901648988829360037797943073681537224688835740019386585302975056407594441371671967189148378942706312311355986845150097852972277537844185473179146573542755340560285491932263419850083836555662754913032736381800256992108645998762669760628683351746794274145104676594431813657625726373265198006947437121120480396500800080620289392811054787367713532916775078678913609528913800883350224304267063122834962720868057067546196683872780414884478297675086409427483128043420417711934896527120056294105097949655936916147387302377408829792070065804893706812092587112038670417750532554422873420806051773253460748087465603163613403103248877271571670730017885430963539756196472264697265481443854894385514679079202737476011848524935317756628580002796362892584438418748480663275979211915269544532927301043001581700314851657883735411099593402177829189639509232609452136610858673331350683184152952777887268988839320201884821091297673767835701660227738984875205084062668344904659809439324675833649242439433456642043492187629763421157250610878771294333476930114547776694125553804567350846520622036863823848582711198397495248637817678641677233339863057479873876537564944348037017018061227418670548788948798678258630986198732310124331982178845337087394989825302710332040840928726572648876247241428779597488977465946431389730511516707406508013980761705045881905946623192854720993596197635672309801951567246809576862625172540381144653435023508793209477982205789793627242623020827582126333517537935907456921026678851279651619902992946425887331623249689743187840873049037253789081437970669012298586822613702911442268980842450315037774459588244002859857913621786872142718738925803118569545937530451105273000780372976833934301911389089574681732319038706143245533711875047215229418807487464657830814198015402398543254588236328821210634571491062780123973702109914987784490177907600849406783443885008881748659920872784496119753644184036276318423702116197452705022266289949036619158604120286482252603798150797429748875411753006982372657660561739600477654539559523887853325022684059263497318938382204480381276882145467707259786292192964123127851547508881275399087775182069941459470317587966917404995067053229367347354536776116830159656755018500032069243755433734061154744025194665188519586125808948671181667709132691560405482814364489125057066823487486290079096187052612177771480129788987841026178859989722412978578651570383822657906501915825555322064056105501581363579085372153684427156235486883018894025403327542173851659866119879520815067570635539986961649210223430745486713)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889953982473151639313117000287705771518614491533318698881529075887171918956182795]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 268 s22 15360 (Replay.Compact.unpack 268 15360 122497233355469157682862981090780584032614280259122244394145133294219819069852271904742589944129520377171335082387054626183161088314710429818462410987238737197710266163600974002372910572195838535157574051103010596702516211876842405424369155459830186658900241870735572887198318727630214531572860657341955529206971984316790229388462250136940417999885115664016943344257870853663012611895512624768146873101457149643740858759955721048440863868245837051688543469453849321853556844534178150051856980811686900087999856341051147789561920336946727143281956619049596364556570729664201761479548564452632060949659566681561935051334406783238381285331232713993329594894078732439905066783846411670579314878446685680029827324881109632125582650571373228016955879916325435811402838993896724262906699259362588263127886398799857674836512658047144451250119209742842134778628118957526798902238913829414519044306952167660606356056223609536347875765479303156005480567287146302408692420993848115747263817751562031832373148577385100288663135102887989084154174607025686922062920969755862949006409026654488698210356760915472486651547137279325366202022123055374346583836062802448794791583792635821790186604561571852035669727838548830803438702237698063807662908173749473913476883795567790991783095942554902175937873016833870234017654981899569944216538322830588069755824931823295869211179501641790577941970118336252309872237838332995161643754496497175069999118148283190988958169439508504878504891158324804084223302273484371612)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823127855910541380764698567600939711840972628832075378851848 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15627
  rw [show get s23 15627 = 61514547649963748823127855910541380764698567600939711840972628832075378851848 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823127855910541380764698567600939711840972628832075378851848)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823127855910541380764698567600939711840972628832075378851848 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823127855910541380764698567600939711840972628832075378851848 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127
