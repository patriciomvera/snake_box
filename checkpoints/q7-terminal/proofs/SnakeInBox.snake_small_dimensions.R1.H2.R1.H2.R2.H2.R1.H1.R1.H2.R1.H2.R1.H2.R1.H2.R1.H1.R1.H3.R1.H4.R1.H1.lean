import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4374799) (leaf 9346855575561)) (.fork (leaf 18143082831885) (leaf 44531361898509))) (.fork (.fork (leaf 79715733987341) (leaf 18143082831881)) (.fork (leaf 44532435656719) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 84118612418581))) (.fork (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 61027123585067) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 4358451) (leaf 99509627953173)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 66528305684533) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 100609542250547) (leaf 100613300346919)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 66524279136309) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 772530199529254877038446444568) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (leaf 4325689))) (.fork (.fork (leaf 4358457) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4358463)) (.fork (leaf 35738356260897) (leaf 35738356228129))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4391239)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4342089)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 4292943) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 50033618231379)) (.fork (leaf 51133264076821) (.fork (leaf 64327672045637) (leaf 51132995510293)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117104230178885) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 65427317907527) (leaf 118205486719063)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 66528440164439))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 861672761804897222335639683100) (leaf 70926889394269)) (.fork (leaf 4342109) (leaf 4391261))) (.fork (.fork (leaf 53332690034775) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4391263) (leaf 53332690051105))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124802288082979))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391269) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929839) (leaf 62129856897071))) (.fork (.fork (leaf 62129856700463) (leaf 61030076637231)) (.fork (leaf 61029808201775) (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4391279) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627952005219) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4211063)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 88520954880137)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 4538767))) (.fork (.fork (leaf 79724190703633) (leaf 114909770817673)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4522389)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4456857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 88521357598865) (leaf 106113677910169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4473257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 105015105871919)) (.fork (leaf 131403384938639) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573461) (leaf 99517816021045)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015642742839) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 141300197744801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (leaf 118211393151111))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)) (.fork (leaf 128107132035269) (leaf 120410416455883)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131405666967751)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353681) (leaf 121510330671189)) (.fork (leaf 119311441649751) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493337) (leaf 1168690358751333830316596461656)) (.fork (leaf 4456921) (.fork (leaf 4522457) (leaf 121510733373595)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610245099727) (leaf 122609976598687)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490593) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133605898084451) (leaf 133605897822307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 1208304440598833875863278780520)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 4555253) (leaf 135805995245751)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303419248833))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)) (.fork (leaf 4456961) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 138000722780211) (leaf 118209647403061)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 42 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 98965710602256) (leaf 117657408552976)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 17046855806) (leaf 12886237248))) (.fork (.fork (leaf 13825064995) (leaf 14362632278)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩,⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 139650057355316)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 16107724912) (leaf 16913031292))) (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 139651802185806)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 37 0 62 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 131955757547606) (leaf 139652339056726))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136355548954736) (leaf 139654083887216)))) (.fork (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2891787) (leaf 3022859)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3088523) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3678347) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4169891)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 27448950830))) (.fork (.fork (leaf 29462216750) (leaf 20201242676)) (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 28522840128))) (.fork (.fork (leaf 32280936512) (leaf 34159984704)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2695235)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 25 0 21 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3023043) (leaf 3088451))) (.fork (.fork (leaf 3088579) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3678403) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4169923)) (.fork (leaf 20335673422) (.fork (leaf 24764858446) (leaf 25301729358)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (leaf 29328261198))) (.fork (.fork (leaf 24764907604) (leaf 21543698518)) (.fork (leaf 25570230358) (.fork (leaf 27449278550) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 26107183200) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 1 1 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 1 1 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 28523298936))) (.fork (.fork (leaf 17517494398) (leaf 18322800766)) (.fork (leaf 19128107134) (.fork (leaf 20336066686) (leaf 20738719870))))) (.fork (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22483550334) (leaf 22886203518))) (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 23959945342) (.fork (leaf 24765251710) (leaf 25302122622)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 1 0 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩,⟨(endpointC h 62 0 13 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩,⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 49 0 (by decide)),⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (.fork (leaf 27852259454) (leaf 28523348094)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 29462872190) (leaf 30133960830)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33355186302) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 1 1 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 14 1 (by decide)),(endpointC h 62 0 19 1 (by decide))⟩,⟨(endpointC h 62 0 21 1 (by decide)),⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 49 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4374799) (leaf 9346855575561)) (.fork (leaf 18143082831885) (leaf 44531361898509))) (.fork (.fork (leaf 79715733987341) (leaf 18143082831881)) (.fork (leaf 44532435656719) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4227349)) (.fork (leaf 4276501) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 84118612418581))) (.fork (.fork (leaf 84118612484121) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 61027123585067) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (leaf 4276531))) (.fork (.fork (leaf 4358451) (leaf 99509627953173)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 66528305684533) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 100609542250547) (leaf 100613300346919)) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (.fork (leaf 66524279136309) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 772530199529254877038446444568) (leaf 772530197463219540782976663576)) (.fork (leaf 70926620696633) (leaf 4325689))) (.fork (.fork (leaf 4358457) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 787387293610801321311109300254) (leaf 4358463)) (.fork (leaf 35738356260897) (leaf 35738356228129))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 48934106505287) (leaf 4391239)))))) (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4342089)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 4292943) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 50033618231379)) (.fork (leaf 51133264076821) (.fork (leaf 64327672045637) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 117104230178885) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 65427317907527) (leaf 118205486719063)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 66528440164439))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 861672762837914890463374573596)))))) (.fork (.fork (.fork (.fork (leaf 861672761804897222335639683100) (leaf 70926889394269)) (.fork (leaf 4342109) (leaf 4391261))) (.fork (.fork (leaf 53332690034775) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4391263) (leaf 53332690051105))) (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124802288082979))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4391269) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929839) (leaf 62129856897071))) (.fork (.fork (leaf 62129856700463) (leaf 61030076637231)) (.fork (leaf 61029808201775) (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169038))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4358511)) (.fork (leaf 4391279) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627952005219) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4243829) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4211063)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (leaf 4538757))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 88520954880137)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 114912857825423) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 4538767))) (.fork (.fork (leaf 79724190703633) (leaf 114909770817673)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4522389)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 123709622067353) (.fork (leaf 4424089) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 88521357598865) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 105015105871919)) (.fork (leaf 131403384938639) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 134702322573461) (leaf 99517816021045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 105015642742839) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4522423) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 101717107875993) (.fork (leaf 106115288703145) (leaf 106115288703129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 141300197744801)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (leaf 118211393151111))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)) (.fork (leaf 128107132035269) (leaf 120410416455883)))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 129207314784459)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131405666967751)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 132507191877839) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132506252353743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353681) (leaf 121510330671189)) (.fork (leaf 119311441649751) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493337) (leaf 1168690358751333830316596461656)) (.fork (leaf 4456921) (.fork (leaf 4522457) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025097375)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122610245099727) (leaf 122609976598687)) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490593) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4489697))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133605898084451) (leaf 133605897822307)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 1208304440598833875863278780520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))))) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716275)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 4555253) (leaf 135805995245751)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (leaf 4465183))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303419248833))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)) (.fork (leaf 4456961) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 138000722780211) (leaf 118209647403061)))))) (.fork (.fork (.fork (.fork (leaf 138000856997941) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 98965710602256) (leaf 117657408552976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 17046855806) (leaf 12886237248))) (.fork (.fork (leaf 13825064995) (leaf 14362632278)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 113261375242286) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 113261777895476)) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 139650057355316)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 16107724912) (leaf 16913031292))) (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 139651667968076) (.fork (leaf 116562057658446) (leaf 139651802185806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 131955757547606) (leaf 139652339056726))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136355548954736) (leaf 139654083887216)))) (.fork (.fork (.fork (leaf 139654620758136) (leaf 139654889193596)) (.fork (leaf 2236427) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2891787) (leaf 3022859)))))) (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3088523) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3678347) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 21543125008)) (.fork (leaf 24764350480) (.fork (leaf 25569656848) (leaf 27448705040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3678371) (.fork (leaf 3940515) (leaf 4169891)))))) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 27448950830))) (.fork (.fork (leaf 29462216750) (leaf 20201242676)) (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 28522840128))) (.fork (.fork (leaf 32280936512) (leaf 34159984704)) (.fork (leaf 2482243) (.fork (leaf 2629699) (leaf 2695235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3023043) (leaf 3088451))) (.fork (.fork (leaf 3088579) (leaf 3285187)) (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3580099) (leaf 3596483)) (.fork (leaf 3678403) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4169923)) (.fork (leaf 20335673422) (.fork (leaf 24764858446) (leaf 25301729358)))))) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26107035726)) (.fork (leaf 26912342094) (leaf 29328261198))) (.fork (.fork (leaf 24764907604) (leaf 21543698518)) (.fork (leaf 25570230358) (.fork (leaf 27449278550) (leaf 24765005920))))) (.fork (.fork (.fork (leaf 26107183200) (leaf 20738605168)) (.fork (leaf 21543911536) (leaf 23691395184))) (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26107314288) (.fork (leaf 26912620656) (leaf 27449491568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 28523298936))) (.fork (.fork (leaf 17517494398) (leaf 18322800766)) (.fork (leaf 19128107134) (.fork (leaf 20336066686) (leaf 20738719870))))) (.fork (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22483550334) (leaf 22886203518))) (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 23959945342) (.fork (leaf 24765251710) (leaf 25302122622)))))) (.fork (.fork (.fork (.fork (leaf 25570558078) (leaf 26107428990)) (.fork (leaf 26912735358) (leaf 27449606270))) (.fork (.fork (leaf 27852259454) (leaf 28523348094)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 29462872190) (leaf 30133960830)) (.fork (leaf 30939267198) (leaf 31073484926))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,307103758846492568336764930,43893531317140859200334999466348548,513829190448619188720340999,29856974738307892275596510602104841,36348583872420101510567642270797838,204715715923834479875035254791665913874,2795589178279578608743152335584827031729545696354209435670,43567507215594198805125342282715160,42512821916204311943080085215842330,180786690887057399296261342489443831836,65041907921175605201674990179909239969990794612772,3763488851832612090560235606054,180786690887057399296261375476134842409,32886730854116157514563312765433374896712696565806,29856974738307891843248747082846261,38944762046103104174287087970193465,289791500574969112473477099017311227962,204715716399240931661029344854877540412,43567269502090665129625028923592766,3169205089899514502266808700993,281811994949073091083036218040371122242,34400878286054996355003299541553221,140940972103,145237708872,3644650234838908657026756776011,281815159004971260743622292214492958798,3644650234838908665822849798223,139865002075,140938743903,146311647330,281811264772426257750606996552715341924,310731423982984743921651815,1287211731688800043706501192404475069912759643485245545,30507200271690417960916900147597421,2991094064391856910206391095407,28337441763843861024881,2206991148294064896001969964121238533673771585601999573109,3169281252668872079474821173367,25962752021863400093065534578921594,3624840776063483376198047174781,34401264525765547754731697400451200,43162096766047774152942870219264130,43242750948432238402841872903016580,285803329997958015855437189731939979399,271180037251692689122488069898568994954,30830530399284353119650688324735115,252567355894381476621443718037472710797,3149471794041146863022618120337,265862395022569459364472591800288678043,265862475835286759219624245176182509725,32454242362093741088905258800255136,2341300877963929563555027474510490168103073,38944454997077333360948870497734820,25962752089563983969351706162401447,271180767438245461506337321580575330473,289791500535351403257753963260164870316,760349891013496714025773096096321950924712764856275118,271179956122054270383555546618413191343,4912455596463784758257670164657,2341300878207387803441047987334787848638645,25962682735907564155164629111148727,37321971159045143031472553543995577,29856945013238511299404873109770426,4437082994599965164110731022523,36348465030176330186136438178844861,760341120219373510069379499691123885335545539798700223,289791500822561956476607493682885169348,2341300881777161219535163002771723456516293,149533593798,34887794776707811614253449079099592,25962752089563983807211123655053514,904032306555553959086944797447808493758212629883982029,4952060006904763897976056320206,41657524977320113908159717963498964063937754140883,3961659608259324773984574607574,42594189297145527381072347183255768,35374632025900666463176820036079834,4912455596463820795857493037278,370210605675735188022168430346980233441,44542568424457712653901311507501283,23447356888771741744569669006987496,41945152189828673927506035142103273,372204367044940739490769006057225261292,3424329589804749168920475707445030308054542324329608958339328795054317,2733473160643470340087429075182,30830976061325863755319075577106673,30830976061325863755319076650914036,2693952182760441666778899550455,3268289863133308068728265838840,40242687689799242288995239051301115,1137509385371621685994188157317080332076561649256304893,34400779250852148744550678072135935,200727545010068633427437175704557555969,364893693692595524530553202105858855171,30830530399284353119650679734309127,305741587804222453912633502745214980361,2911758290802529200292499755274,2373977959347879584934389398718513078210829,4476666848432088471460024291599,3704068939758483449699226030352,24502874109260193320881697697501458,265862475864968302991017218532130722068,148460835093,5031294213457524220588436394262,3486193907448872446047302979863,22392612138036380899976930207600920,29775706427637671673137684370493727,265862475865002157194043504385235357985,249914984625692740376979467476850610466,24503517952928574582014416839184675,180786690877146625427060612515202601252,25962752089563983933327306921513254,1644360053834124834132871930343372253204779,362235237938739197499084771006273753389,34401264537855543892709526683783473,42837340469862738669863241236418872,43486615319706200879726026239840570,364229079932416571308440481596694270271,366887535923986403054248095717254959424,44461359499843887198057040104984899,45110396607160740651623352146137412,45110475893359959425771834543509831,45434994447018386152554990564086088,138791063881,138790015306,138791981387,138792112460,138793423181,41944676733798531495709248820711758,41944914447302065171209562179834191,139867361616,139867099475,42269195287456958222492404841288020,42269433000960491897992718200410453,145236660567,145237971288,145238626649,145239806298,359576781709455861038937973864737476955,359576781947169365753277156885713064284,362235237701025692784745587985298166111,140937695585,42593713841115384949275560861864290,142014452067,42918232394773811676058716882440548,143086883173,143085048166,143085179239,143085572456,143086752105,143087538538,43242988661935772078342186262139243,144158789996,144158724461,144160362862,147384471919,147385389424,147384996209,147385913714,147387486579,147387093365,148457951606,148461097335,148458738040,367552149684165356276360816226419544441,44867086978116139380684467528077690,44867007691916920606535985130705275,149531955580,149534314877,149531627903,149533397376,370210605913448692736507613367955820929,150607008130,150606221699,372869061667305019767976044467540922756,372869061905018524482315227488516510085,41864200768830801872999792976761222,42269848960903835281478738002481543,42594367514562262008261894023057800,168822665824880815809187060275447239049,168824612936231784131209582632728138122,43162037289307330768059620097659275,42269611266746657269405941041074572,119639282215865296166928737912486236557,43487744333112172858460556668047758,42270799756893072633023721590886799,168830454270226657116809349881002070416,43811946032154885476094455557788049,44217594224227918884573400583508370,44542112777886345611356556604084627,45191149885203199064922868645237140,148889438561396113901364264429764612501,168827858498169851994921370342022844822,159523262527675440884594720916302336407,136926386599331871045230000882409673112,44136484395272087592125245222490521,43893095480028267547037878207058330,44461220852975272587126889360789915,168829968126274669853997254159465648540,43812342201985809133755960339599773,44461379309302662587322272380752286,19148456740462739700920832449974687,19148456740462739700920826275926432,44217990394058842542234905365320097,168831103921424778598484417481879261602,45435014256477161523720047385776547,168831753433968778648032147968334369188,25963197756440607443559670334099877,32778889669979767178158737272541606,37159692081219635016118158491750823,5031294213900534324130001359272,30830976061325863755319075576123817,3644646608061341711345616720298,3644646609242095408873055228331,37322020676646271670718814619046316,32291636424574613711617968346075565,3089975717721452691906410320302,3169281252668908119266956415407,3169281252668872081673844429232,2852329912262680086762054226353,2733434475017242671953838477746,4437086614293784211702045217203,4437010451524426632295009489332,4437086614293820249297304687029,3486193907448908483642562449846,5070913132336882697304813867447,5070913132336882697309109883320,4952064843050818288247934423481,3763492480381300689683561189818,2614577723545570838075144278459,3486156430305742534773857849788,3486193907448908483642564022717,3486193907448908474844321943998,3644650234838872628229737812415,3486193907448908483640414966208,3624840776211147409582807519681,2674044787859293618926168248770,216680227991626147812073671582868935107,4753961791930654664802058637764,4753999269073784576075503768005,4912455596463784758257938600390,3941811461496542637806823084487,3941850147122770305940413682120,3307889435804919377075756274121,3307908778618033211142551572938,4674761435005335321266385850827,3466384448673483194015612342732,3248480404358026903089242706381,3248480404358026903088705835470,2753243933792595895187973280207,3446574989898129970780940669392,4714380351965818014969986159057,5031297842006212819711761977810,3446541139975180761164048896467,4575714142308998702820923478484,215350837716757361802056450171237142997,4753999269073820613670764810710,4575714142308998702820921643479,4575714142308998702819847901656,4575714142308980677426222141913,4753999269073820613668615754202,4912455596463820795851050586587,4912437462133768681051288768988,4892646137688395506226247963101,4833217762395335503453115126238,4734189810298395324043813130719,3684259480983130226464554357216,3090043417567351111140193866209,4437086614293820240499064181218,4437086614293820249297305211363,4437086614293820249295157203428,3169281252668908119269104423397,3644650234838908665829293298150,3644650234838908665829292249575,3307908780684086572791647113704,3307908780684086572792722690537,3248480404358026903089244672490,3248461060364195340917863092715,3248480403177309174984658391532,3248480404357900795702069694957,4496476307207441694694159094254,29856826167367962444069992995918319,30507200271690417942902501370663408,25962603507745050016945417319617009,36348613544294680262278551577203186,305740695368295163999969028906449015283,25962722379003041012127721604518388,25962722369331634563314672255537653,41216391921713714539212265485668854,34401264525766285732600836907078135,92815524346369336322367099836121172859620509553144,760336735714396183146176058533612754111600567121285625,175400714450346771851381695739424308123924785664506,26611551472501989533895802172477947,26611551472501989515868194491077116,35374939035030261663501614721929726,22392701337419202919728546404504063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3624814772609950710685913728013673712027311830337714250534328224272437692741249097749198455754998628814839603175014382766354945897611919871981306355914868808329471741619333421386352641197589098479622597739042795228810559647213289917821099907836983821831980607453852111608614023967593245102954524966507206312284383424289792430004166508718701596753618711763329810031802369999354386625203385223995453783249648103737248279913990804183233969488321758237873795350250804472844129862905326713687930791966496823632840353933264362515023039020884247866799462271782867868839861963141613420962578309789801652755444886446615031959697492317551477691084191495887178923614768278627772984213634256649162567667230479641302242885102814461827988753403185387047107851432240594203451443277060547505854667562378203192757763839580766178539187790515051000955903051566434872256373295771374074433072534964250842883811055932353603003874614973139911642557663396721041898927470891142735729558936041395918402128683908014679922822006865389098861382770667286993023792032897707463591554426964994537760522816994061973191101691553248073270450710414942704648379783924557057900312961157263270436242653460273838138693587568565215615291093942551390486756650763563070504665802690227988941321225462105073883751915086143781701883839538549610455805208399860416790814368424302794849994898161330006698520420819813022877601891034318222453218939227710222796639310313752955826812045982417630556304999106915870197479471942582543529779894163729172195301939104710402467695332335684554809437216657450646030408095460511045086736387937943116840985264935271367375693005908486271558497299581648498890819233194493468319376421398158230873462350140313145133423515077416164650374619487005786742567865187651249803861230466987218542723643024939575967709767090302931941293521061478876121630052053455680758324755304503493433197525931901438772485232434030801846524250940492539411171054262589240958097096644344238601767593247044594768122162281233132592338821083539251966712277661011112282387479528041503517520470080073775450869569161188727469403586979058671026285713030654112233632876069075654760836421816130654263401684641668143262308349203219876433202746829293070955203354136736429284221691475514155213446697648596356884165128087572364513490945948542537339884205965298517273156343222210712608905479159263501011584023636412650435027434372968228297191080638944844484046837433418666230554274465636422296875753646582289144567077025844262078703125686268755213895354057208249273337643526082344828789997231530994357552527234952960823112366228846557607430135162000514132590630930607844578094470620679329232958152704709995719006111412964266776196516220585707941714346981321370371626252851514096092172288432439646741820859234545436948209563189460027792895477654990556754534806374134934344982996078233619098893034258626951978377282239231244773112337650201588622700443390300767713545246526158987351089515310430724088782449402271295949205496455160329344190415133504716144582760238458767741859083437909720395066221385774426266480297468500493639715386840566045077582219089886916282794268989284253025591291535818080866629549380137117415327830778958218569283899245105852333796570015526009991614846010444144748835208654739071114721171974141289458573058875243823562419647758054889149727601134952189418195266473780823026908820046927026826540004237121854067060046703094130740353953949607475392522477272209704340568096303454524396143946549405688905594843423658808298242122867167417468173067813923593518255342961104906733454047946842751303690219507002023724693413436695099825197107638761856901586394513806655752803864813963416558547351699362869618045827053114190870987739721873238291559180282182890978118519198806567561645656159824484096840053979209066260339212852201678673545585142831963962758855899394820017647918345979820870204306151634682810561168923812724928089168480452336519990520291712204883573673465209361690573687241721073711159076001758595339872162263633626994549162456877042547496154717942449946415235036233116912675747272027481212462166281650182449201690050698269424817961927912314904517133645482491441860080444093345602030184367739795366998834037190799105761986714144802577991165863844667434351986351503223213054020700173454439797873533680204259819668460449292872059758)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5620457541502900817219817707998975871757128193,249914984625692740376979467482219418116,285803330275256584802972368094839116297,163707095676245912167820605346989001079831575925263,36347989610424589072672802137444880,252563705030931376126233574522846286354,1287211731688849050349675144389069641672595000064741907,157130338340923956260304210153492876997173915685396,2308629782568823610469485178274284269998614,305740289611161948329642283204863234584,30830530399283615249872336041447962,305740289611161949215212099532488086044,38944762046103104066194100110496291,36348613544293942248382821322199589,2308601204166914234778217746422488242590246,163707095806914341065460975316924850280854010991145,26611719851690145441419647567270442,36348613544294680244246560344674859,19983809010724697684683687476414479662195315246,24442999813296436505318398341138542799347356210,25962752094399687247816819930993203,25962752094399687247816819124769332,25962752094407951443202838046872117,36348613544293942338457013966606905,3424329589804553009491244873540470740817804855769896495523575317336636,1677031144686099795064038543006562897465918,25962752094399687139712835882324544,3054543353178632075597302829902662729667139,3486193907448872443848279724613,265862475865002155865607695309296112199,305742967057593103798700479629672976971,37159860451945310204367207345001037,760344775445457603152831351211162691139635781748855375,28558900523671823897003079251268176,28558900523671823842948886727496273,3005542694857550762757587873009091034944083,281815159004974888111430989679873495636,751327671079381300143742187551609514912241527158018650,29856974723799896564089489206973020,3666789717468756055520180534594975302442822852179804280407148453794402,7405832655303098032860191660972618321080153553078332101220,7405832655303098032860191661111268814701209764465127920229,4575714142308980684023291908711,47489730822237565450709589855320293242477733425583309436134607643176473198,168821191800840131848027118312841203506587338117745,36348613544294680244259755021210231,28558900489820572764194761377583738,41216391921713714629284258033078908,41216391921714895220887385137386110,36348613544294532688325962169225856,40242836246231619437187652528804482,180786690877146625427060645501893612164,4912455596463820727671933407879,3248480403915305045320213467787,40242836246230734317731287641002637,348928272010818129802198241841128772239,38944762012251852897356984680977040,341258444614200919313745958197302217302307576102359699,40242836246231324307301269463536276,40242836260739172444787531461333653,88431287059663199562113333663126607758584455467670,319035490404372015524014714357975716503,5476929649892202222477537251992,156864157617870762744337563727712850585,44867176101329992963947236874850970,397739251164516792961962654,19148842992262549350840910433325727,2989209138729811890613515496896480644371105,446096283949101959950209703,353583896776798888393265819896591225513,26611551472501694385977413647635115,11683460271360928952060639893885614,28558870779259482215012583921947314,52093929536524157817526,359588708360514027078129786800073282231,19148843016445345784024781799428794,265862476172049973448723401007897776827,289791500535351403848500148974770361021,4282233123276535247531950838859133605558686398,2814898825899734948486219871193763530478271,244588336937369965121498335071832543937,236968727547448260767086522290024252662352056466834517009813836487,289791500574969112473386983034631885515,446104400660633770826765004,289791500535351403996074101564446773966,2983764622806406099986265253967833740546768,180791640716103037802978328794078909138,26611551483382321910427464744833747,28558900489820425064139181500928724,615378959296248039395660503,2308629782487614741473922008970908514128602,3307889435804919377075757355740,285803329829580036330057194135986016990,36347989618887069809970807240135392,35537218114064400044272287634526950,29856905399158139304706844298580712,204715715923878005484186006542571311849,200727545634048443732645679314963469035,3644650234838908665820970750701,157129178440825475785569305188822543174088672088815,281811264772427466086040704641112740593,383589347558313414523857247619236953144710258435346368362185306039163211223798,10794834846150292915268020629002363708123714298,19914371984280752450276400072592597764486571597561891083544396689228626163215282311934,904032306555553959089378854991524403604803207920096005,36348613544293647100473243922862855,372203474579310141894088338353777873673,134472423808343525672186717381100637300792832267018,92814810542832622876906183526533030314785837617932,29856974738307892383735682780533518,148890818171323721788039230280485049107,271180037271499730046202059479529034516,33103021951285464729818228757009177,41965017434389698994899431035885241410077246356048445281603365106438443804,291120891097433160043116065561255809821,1287202962679106736687261877917840783126101621098418978,3763488853013491957046961410851,36348613616830967308897254302585636,305742967166545125882749791263095395110,11240925983341441521007394059237973753093755689,3005542694289365972313261200416700790412078,30507200271690417996945697166496560,27098388727737259745465289083917106,3644650234838872628229469377332,22068856289649154070303106226590522,252563705030939839788697532302248219452,25962752089563983933305310782460733,35375028196935940409237765856301889,12163153803728328577565910284213938512085850501961129136964,249914984556359633187161369094332781382,24503042582760059558288850816504648,92814007607106478377819978975958875681508904866635,289786957275600183955413381805773591373,34401264526974473574346300805321550,41216391921714895004714603023602511,4437086614293820233901189403472,180789044280397931634582743388680098642,85508105368150102447628187303475393256966192436052,372202663164052316589805480618274984790,2047303554053635309039967933707229289091927,40242836246230733993472114470327128,57868744179562830861597193530148325863003932300853175597429772981887112026,43484089617517742749910672974078077134029203805022,22124680539817591831485038769703506774580433759,25962752079892577412450068075025248,36348583891762914624417102766183268,180786690887050145888953636101090939750,37321971167507476194809173950993256,3054543353178632075598483421523380140970858,348267877318712142683245419468543038316,2983764622806425916699480968589982935487342,11280538133259982205459231384879482356524236259778277806959,2308629782568744379888528690664498496017266,353583896776796470836774495817057768308,51026487198542791141874726225649425525028707017680995911308149,354245183993957793293813470082250150775,28558900489821015504066916299674489,455767690506018993347859324,4912455596463262281318677255037,2693930422095688636439908979584,4328145468409266096091802047363,521084514452082658616742791,34482612054923186013206216188040073,249914984625687904230979170984479331210,36348613544294680064089377620136844,271180037271499730046202059476307809167,35537218124944732582975341588059024,36347989616469661018706706166715281,36347989616469513300632327317918611,29857420400348812579478538015904660,318370714077836973693259138017022382997,22068687851210498055109441380160408,364229079932382721090325315015321424793,30507200268063640447961637977887642,249914984625692740376979487264837768092,28558900523671823842933482558362526,36348613544294975410161736666747810,3486190280671449630956797825956,26286993318060046896767398479762341,289791500822568000662839593871653606311,92814542933886252825460944645216400648388741108648,180786690877146625427060645504041391017,29856945022911246021895213595136938,38944762012252443193167331306804139,2901971893439053865579837921443282954589100,24989701541982181408923888724874160,27098388731365070240011506409739186,281815158975264327168581900466495165363,29856974723800044570442618959860660,180786690877146625574670626888589120438,4912455596463658604682418623415,3169272790188170816862733472697,289792230989302851790598324310127547322,271179956122054274515680266722927711163,10544838505994917615988695301111162089145938901406823224252,281811021314183953288591506789509632957,2221512846854096914723077707801737365820351,34401264523347253393620483181908929,281815158975264327168581929058360890307,40242836246231324739686415571915717,2896650335486922270927977336381814061732806,119857585710319015125355296985217002404918193132487,271180036964461581656322212317681587144,271180767418438420582623331999615292361,3644646608061341673967591003082,351586728002387961548005855961689461708,7405832655303098032839588059269133716424428897701885907919,281815889647099267244372945263656178640,4282249478101933452294198662470003727112934353,200237054279921088218545874385005238688609055216595,249914984625687902164655577962431288276,10691910169163352806344408622477431478374183553507003208662,30830530399281401352353118770598872,34888101777375073651259213396513753,265862394705648344612942549387177366493,2943916169519694873247561717574021342166094815,281811183622980802515359192178484319200,265862475835275876673440246468148990946,11062503686205093260427672151650747025093366755,33103002145452433817909320525550565,271180036974392908297564157524103140326,33103021987555305858152680596968424,717521946815716441880821705164445294881978920020289562225969370091,244591987919657471765212120125478966252,249914984556357215335738345605862003693,92815613478563422676170407107825391442510479299567,285803573386873259675482277098955412464,3486193907448872446047034545138,249914984595977343288292189362085073907,13535766957514602855769062437009804349227656935853673878518,36348613616838051020773140957500410,36348465030176330186129841108849659,136649413628,36348613616830967290882857672152062,36672854822355668758200520307479551]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 173825355704330193920592203470196928500132632588684594784064494588925601274247337486476473223741825449651681598543395305700579048026748791886633326604950126879830381938594661518561602157677684222708481373688531581793834015420019417653699480861052337990662773080131865783001620883559635026611878713604416903749723564302768763979606687896321621919108747647704766948379758389176292129861298426594261938300761237067880955842517830335604027566001407224087921935707854816449000982663062437955733091383049266635017530125999988756694357853245577751246702730887602652537695292812813924880474185797204424561733511078694067001764740131920612301006051338764946236142311983201833498239865176058686991464344459860142252075550354440664961318850067105583637157132342033005206996053397821365651302666145653371286255413967782901234011195074982817308918910633145243845642493611589449673775028756668776589511727467678179130116534924607621628452434237306471152312745208535469430503429288118819707773651985113885015157540983573306461573748790744309240752048508262021845481238496217002232214597081958600495503226384246936876965308631628734357269834316820129662661888594327423910581879903545772740797072523064963794072597008111832414822706840081176666403057914342086549363398813378722668926790944368464321101399030959856108232388891676352522878012521904694496526975987702583565874299399765510987041972108859995324720458962706232678989920040897657205009822574360106805529056171854180297419403987210338208344417890264136961662552158559586255226333854625255815349032096562746949027562065504932096045636053429012363610354607514417685375543217624067827972079722379759681115594889151934426851196799013817257481875307450394640299487978277609791772697523344951394253341947281019224686170735035931949884796464641913485996857942302944995301523624036782654948428683664010497246927353283670979829198849035066553799388617253819823258296924589604592543634518828770065713726724903310702466024628414285723182935192467918932776769549607412834319588312267668807904599296495249585067889173966819275192148727188879912196828124693893735736216479301011647832778938050271508740865842483893446341866104465704944063018358006653734563497092783456769082981142147819734608361900025502894076116110328547674688690737988988530581587194749388718294739416673749883863262532720941110626411607024492112280376809656359832135285410764507881419820222616056771025418114896402877501544383286988666408267910441969697167166187226997949701476076447140736733540652142284797393901335993174056088169298205885316811132467254495932560814207521504711013376119769710714377560905203895289353995049547012678516192333771524813039363920813987069085205498752928961757890871030512233772652846815705906649333300095004078395168090153517957390387717148762295434337363738543069459957456348911034304807120991182429050340069338864561591745719293539515401136574990687549001754840476812308429582422902100890921175809482966755036675046576314613631504183885921362924171502156606097475789897125348792171741427741021344648550891161215938675933493641366348196100686368024385624974855660651954502176244686053449302481043603171285462606131114343908835920295030942974947854627123452646781350832096662513988879661146338413733164636439750320220395535304946247226577671008539118612687855243902838675580929406366885020425922093003059057265581931078101886107907772447730611685734970055364880962586250115484120768083401727459879088126511170829638944883177733707403814700930261270772327815089372617370007926885112051663599713880949329972110405304137362283879936540405333439955289134191184451193055157431570628436292805130404195967159258434742284634857635885843571162071334278091467615261207778227340414859532878730790339567174911547114319142783121591634800516846138782845867856827655642958827327798113966611333526482490230623951783556796510402261286635682283643199361388118989270163403214029751592294061134939700150118819710726)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4536115777825355249546074100742,54455112777958980424711,19148456740462739592814643741037578,1426203646406363384273394832395,21905774902143333542426947486848012,32291319492581300620417374741435405,32291636405231357677767748917236750,23853123972658047144816119916893199,36672854840491326993900825301062673,3169277632975053047279622984723,3644650234838854561045811729428,4437086614293694133112160031765,4437010451524300507314308256791,3169277634155644652601455580184,4437086614293658086721343984665,3644646608061449813135206028315,4437082994599965161911707767836,36672854840491326993900826643239965,30507200268063640285865039963526175,32453915507237153225034192329905184,5308427139790646515001352918049,5199430377267353556949168985122,5110298694438806177156432040995,5387754442782237254898101228580,5427395123654208079483262866470,5397655544949697129464526443559,5348137943378281918468561474600,5516497788721093635854842369065,36348613544293942230364024766207019,5159874335076400882013458011180,5358043881839388128300522247213,3486190280671323510374143104047,3248480405686318590380841636912,29856905399158139304706844298482737,3486193907448782354261667222578,34400779244806634040597222914266164,2693952182761000181303219721270,30507200268063640285884827950683192,20609344901607516924808611812545593,20608176083081965570449878471054394,20608176141121031749943739532055611,16714646801676253789700927842096188,19983776343617473274591194992452153018038883389,20609126968539388409911774189392958,20608176112099727232273299628495935,19473054507772880967357754018108480,20608869445577374511098800090584129,19983776327666737325172204517606521071232881730,92815524346369336078700886024534292327392979391555,180786690887050145741343654714395563076,180786690877146625427060645501893743686,5308116408388396331776202835703656451886126152,1484759985806680734566151157740958848232116842340291657,41657524977319448158416254658033963592196535981131,1287211731688832716795413882423629771671471279035389004,904032306555553959089378864881746533872071292051985485,904032306555553959089378864863612351303845885512193102,904032306555553959086863776766251526758219632680899663,87588128273402520507124119655136813270384987553759181552391248,447606166683197760683615782468577704922341420401486074406953391185,48552154674371923907668,528338069369770433664980053,513830959534394883568505942,55635704398676391728215,44867007741484650152229848714679385,44867176101329992963947234995573850,44461359499843887198057044671304795,45110396607160740651623356712457308,92815479565184591517281081218564996440693279757406,10794834846150292915268020629002363706244437087,41965017434389698994899431035885241410077246356043609283158967218520298592,862311481966456641026256861575338835238032302225819112693119128673,2430953611362396539340380868236401094297677196968004233141626540062892783187367010,37159692092102476203906832300872804,44542112798440445962242664922518629,33103021952493062383989320865027175,200727544980378624075911516424575161450,200727545039833596032168960623320175723,29856905399157844589200000361731182,249914984625687903788257317617523233904,271180036964489387983281088936362644593,307104498373771494882153587,297767842154864438412470994213272982648,249914984625687902164601508378623775865,307102727558389216710104186,271180036964461581656322210144965104765,194750936535881156862761511874672274102826211316865,30507200271690417996972081419129987,249914984625692740377231636070634525829,1595404420911676969007388216165292910117578776242132102,23059569502703561583224357057891538744301950091,307098004867506436405859468,289786876145961771415217476801295684749,244591987919657471765518364900140160142,18912017503074834491123397641775624511743595663,244591987919657472651088220817162933392,39593719909542588444285720059876497,307092691088311704374088850,307098594983146421737624723,65887010150625506511631089732596156705984235308453672570164374,271179956122054274810954279288916677784,36348583891762914426227926929806490,2613538739745701888621134155118281042039963,307100366086913007689274524,307102727270154442511881373,307100366303112178082124958,307099775971259828217975967,307104498373784689021686944,307100366302975838640280737,307099775863050291858773154,307104498445846681106125987,307100366303098983942591652,307099775863138252788995237,307100366086776668247430310,307102727774482833986688167,307104498661913910103643304,307102727270018103070037161,307099480607159876518810796,307101842006574093455201453,307101841790401311341417646,307092691016236518150116527,307092691304484486487872688,307102137334557287205180595,307102137442643678262072500,307100956454758970200298677,2177975979803427210865569337747048438961335,2700649695394632506617550450498360368829625,2765985240126282343222758769305511493244094,3005542694857550739783865175578043629311167,329669314657878821866795643338291025088,2700651025677343301486909396623889470461121,2700651025677343308737807983165050343265474,2177975977045039327526787134915103917872323,168831104307700759727837183830066074820,12132988410529487845262913324741374078703899845,372204448045827342873087135775726113991,11329998274433419802248737673462856606017787080,2765985240126282343220987881874435376288969,2700651025677343301484253065477275295028427,307072276311779123620624001679806043340,329669314657878817292039203427992343757,2613538739745701907964389990706762773566672,281815159004974887521045105129060308178,180786691213895330036846605238414873812,281811021304280432974074240026029593813,4437010450491282843585693619414,2989209140271225485962591061879407082083543,21905774922697433659117078279460056,2700649695394573055267944451334757364929753,9809162813379557668365207738423880430771185112591521813722,30830530399284353119661683441013979,30830500683885788332508126117270749,3169272794910591327533938545887,271179956122054274811332581657615799520,30343732754501496582094242084230369,29856974723800044570458016686970082,1481023845552534834158399017957915971818723,271177440786321753299694849295800603878,38944762046103104012139896580642023,40242806535669791468611287131788520,25962752021863252519119547878773994,297766625527204496146905902017716163819,271180036954583449817358817478283367661,2069001871613459173593639282693170227156206,25962722369331634455210688206869743,27099507848503397337614082013336816,138253991913213185178547718289151759602,6228819238102832830536411898198665575206750208203872376051,156867321842132405853503949265734341880,2384862337841872064374719185376481214403833,3644646608061215570974169535739,168829806045311986642802978378218902780,20609265639590651898085404767032573,20609265654098647177176492921984254,20609265654097761733460954863506687,20609265654098647285262883978876160,168830211802448826729405326532506195201,20609315163236851997049376003724546,20609265645636166547960479755932931,168831104238376108968440537444916794628,168829806045304732054867622475435775237,168832483491746767561028375376466154758,168832483432325647298643600667748734215,20609265654098499603223903245571336,1370957967805201417163056900149885376535218642663904521,175391526543324977234647383016854842881073394095370,90798228268979008627375988634991347154432779440581038437700876,90798228268979008627375988634991347154429236909103140266480909,168831104386928924013997778607467271438,16458891953818143569227199245614054489710499097,111889290099878255993864241096969106312533151202502296229811482,1383053772015681251561980259238416332789019,40242836246231324793692236832838940,1640342681017776440533565915322139293612953625637623070,1383053771122908542917751762244712368837920,2765985240126282314206768085022545616966945,200602429819953483517206547210033536046878400320803,13756446315397729483386849622775692888435250346410595259685,1383053106914905528616403717160152161752360,249914984625692740376979460881928394026,1776422701534002237245018702597052342939076718324996611469708759349712845467227378189363778862,24086187878816397304644854518898298580720031024,291120647708510662520489239448689251634,2373971310124390039708249346692825772102963,2384861677528170867729588498985098323629364,87990549363443588043315068865755395761305804791446375331435833,1137491850117456723100088906381688547413559901971453244,291120647708517916223070978194240378173,19960139378827648578792758921860416,168821191800840131848027118312841203530778204542274,40567315194272303165123300609856835,34400878286054996354726196572099909,13069553010992042246355860416995210182237063697913593566537,1383058424394796122671637311369066266924363,170161792686515289028049539732460672335,281815159430835933474880638420690146641,20609265654098498594386786967000402,1882544194381566052041068097968746529155351919469771518971182127625008501555074392,44715231907040337171801,2991094064390740015298436863324,307095642855620262333781341,3733735970368301969457898132831,1383064406164284941300042011562697703167328,190364379786527528689797573576860951731489330009449,307072276311779123619326819836822525295,760352083533534406907293029935616076999537256850560372,53011586192438500202109303075737860431244525973546100004536615270211818872,23853926181988661291393373482095995,38944762012252443265240331392652668,15543233681096913558056516763900616580828000710398544711475544422169170840517574432150,96422560517624328762138715981481731736364221555182277890577826,324943386133170658305653339430404244354402542487664904769546113718118271488428810899589429901535283889259891893821867409811805646,1075193414151719963449012109067617760743441357120119726213570893819209018522762516679675989804904824444373,353589089083546430226425327349546456534,47694088413310945129961013017315698072769452540235270609418178672998418958267841839619740218902458275066774631288475455931569289209354222204435431534256533341836793,34400789148326948323390906708563451,210884966832154148453423285929703959887204434551830439328695561402985571173572356908553727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22270799169884459091111079115708003091564343181947350367796165423362364738529507372073080526869919953820903803839793509335114585259931447182874249278449682104152034117108529447443861490030729904541497931713907180685070311049932872509861173953901674416225396027247292295672503548097162129235835796634344886254955984902350330735484291061479293860530295881402432551004098753315353699052438792756934911337881045917012994445583501785598212985432135730798196538531534314768158253183188617850277389646187027284646133738060727324701758334604554812144200823827702441258729039906997259660879151019665736191636680703196361728458671441121356322230732665201589114583933756160932661930544413105088295746404706714701023966745038192453103360622307402520201195666136061831910848010010375830287437492379069282796020166560503459542496063744384372610048273865911239676309624086047957565954978340858731921036709453108046780311523708366212884015807206821160356318277357165963222272087608578889990406649354437725316206927882969873436225263189128969709649717758102007779769268672613563120928880756944625770621668564993633357515961891897300781997346824216347925332882499623414663229478484905101364795849903232127337409309664185082019329278970324720547507090184455688552115089530339972373899359083839757269590289160380368659609360772970067652787124196157492872608224051286434309970279865805070871036922261991150016706533301621678107644897809231126316748939257160853182087449950873314170987651361628656797994937687302672294420443925567617631874592209382209613709514664665269151512558432279328417299962590422470229756122226943708608948587710393479606220662440220330962782870144691555970103081757416594861867842130196707423318078009819083087115914951766878769898016067284442193843361469613801891114599910829305222852090067971432380421946827290419670644919705118592336383227550660981266017552606935754633777789768896254358098523684869191685916726672988944750675499178883440689837113240412564018517001102609854501704485986187699067363265720365393745379699273253981052588711117492022587446530211231245464615801703087699597556665327862034098803821588216516540705551833379381157884691390925425458639528564264934120124678305841743157047187380724519072602990749568211124778530746238569985549477224759856463474670770701489528569402542779976549283971413108905565773045246115221997218093012370301575819919860435870963479053709053527909571427287989494946197583571816368775558115691373029737258322619114748690303293279850733229761398331102756477665356814348241351973688331801021749767927162407144731093187913664302770149695093948923390229959946729691906250395561496608622215615905947447926621341756046009973194119162650851180464554760363867028931191592465752716714992785029539827810598812408774514053490048028206848234629834567271533177603756523958149721208834925245632411459802579982709537122459912755809574138511628635167061104299207835527400792308940246677133674456564308688691162229665789923878132228960651562126185599404873932536880773801811832963214373466781409559304681163794256508296459686228700998099082778360244112135055608857738924503589724372241894019108688823472707734644268143021857795104480456317094182235092813941241764964212401005821401913821173241346251046545563415439597941449160091169570590102270533917103844744923024854328922293548653918182974510883255245453475471911063087989671860156253163862503197241873830199013846950034645033240465096791301433751753817131004010600518672771629906071233488363409577380502825438185982968439863613828034321277794828791189431839066450295804676152734418637799431495187307108296941897806167091468368860394305908503034757086529111171457316712317916249508840911738524869791725070882768908565669467214224515018881971827672835331970404483858457433488973400935899279661155874938896997455255220921484388462238090673667330742085728222998562353355774219626067293541425873083727836865171827854427678)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36347989615260735199092076455138868,18824324433768419273541641257096765,1436808116996623599124765608707247961627903614951757374,1383057094192898005207434021762363069699648,16714488301824730090027308998465091,297767842154855974751142071091638736459,271180037251692689122488069902327092812,3248480404210434936088977512035,2983764625646537625490406682335682154567272,36347989616469513300632329734067820,15421794640535475389754200558765667300885893592943958914743163481762776200998849451629,22068687843956943137421666868926064,225985960004859883121437423467369731698,44461082167422359932136099688846965,92003431775233025965426823003030048837588182925086700915299961,1383066401060845061311529570453636579202682,175391526543324977153517745811174196972695677441662,11330014615965239826388342536995014070739834502,2700651025677343301486909378609490960979591,33103031854804450847416890883315342,1104521098978861947449668380842029057175752682901149332,11330041810637965795121969092242509384863979162,25022819149240489847582151385912050114774374043,2559070961079120764724585676503637125961372,281815158995067740428888890052562917021,24621405751618486074931022498574361195305703070,25962722379003040868005932969006751,170161792686515288585255624369393505953,164843095365997562055793276340720113315,310731423478434250561689252,10348547685045391043256783932232281777516058278,17201523623840541539299230637102761,15421727933437339824051155698873901368696575157881801179837502956015221096209254323886,835967140690066842693339587155652469989094301820772304196784428721,310731423982984743922177714,353584464723875827563219733036420634292,24844413188981310638568405450743003707817203382,35421207493800379324088,24503042575498092006571339790325433,2703769857682865580741826778811,337644682632602820524849223268886255296,3486190284213278529707221980865,25962722379003040958084526076073666,20608829785552950962052494952797892,168832483372871879398229335429139273413,28558900518836120600516957018035911,25111423198109535113332885581654124277511383157483258131879626,7552964202039888681551870985883288603421395771230087878348,5476950207681667727348360910544,44461359549411616743750903688959699,45110396656728470197317215730112212,15421794640535475821129804287519793019239623621814364551756856855976705919455252813525,4437068485128946540528741947094,34400759436557670040780546606634711,3169277632975053034082530236120,3169281252668854067275066939098,329669152269845343660619731597900781276,30507200268063640538033633747441373,319035328422419143438232021534308177630,24502874143112625009266541457872607,29856974723800044570442618154555104,36348465030176330096057848561669857,2069001871613459173593639282677774916884194,319035328422419143438214007135798695651,34888131550802225155689387042215653,2983764622968566329520863999512280167749350,10794834846150292915297037800674564365531322088,35537188440981190927180290747733737,163707095463903068420109254433208756959603638671082,134472423808343525672186717381100619281996276274925,10741033857842234868568733911252326580730938537767035377390,3016268536164266604342101360234427708220789828257075795695,110085996520842573825036166570855720441425934495064378822039280,105258708695825956097131514980273238888610954925605628286408433,229802758103218512212044445552825504047262901722280995739334829980099625228019,1955782338765477795179624881214126502516203159441376172905489028094708317716952435112434636532,581530805432814117352052470,494488146420560816773207799,2060145019191591904061881325304,110282352043646277457852979897662430396886672847824352720459514,13069553017935022462891540099868034113827436979845639280379,36224031551856576092675769817607366316847058720691598761213895829276956412,14552454770966546327511193212119891912561359442233628352851764657788781778687792705155596914104061,14604483842678171126063670352779008,168829806035401209379257223653344319234,110085996520842573824998053616045801718114523545050226471147267,25800473008111846123168991139436292,33103021987555305858137282870777608,4421878881678366561323925612962742702193758389076683844097415449941770,20609433957118720308205377103206157,426761587546799704031467279,128627755303740464926386303138740735911641366763281,980554908393378670689491457812,168830779254309850024845203590966679318,38944732321035051327637748905187095,271180037271498519054347108591663322904,92810974248347523759699649386025763366454081722138,271180767438244250514482370692709619483,92816014962767690949639326276863819189134733285151,155295878921107452518589516111337754040458078328610,30830500683885788242392149883524899,11330074484392141520156611077786818889632716582,11329992833241945787864406443752662893932255015,364888988044835015278616128166884972328,168831023039413062492674823270498178858,1776421706826680192610371600932508347031515489778123163257369173162404685914183699064396846896,28558900489820572728165951742056241,28558900489821163132080308456265522,13560280877932103497444412770266746241533582220033103501108,92815524346369336322367099837744558400099034535733,271177440786321753299694869087009904438,310731423766811961807869751,271180037271510610378578591142101391161,760347697824289603381477589583668788576690409168049981,20609434019986847785215778357647167,28051959691997847932707919545370942695170572260950848878433400288996366145,13437681244164154138043665925510388807126170897406887335746,289788985546274739647263435732494718788,6228786308278691303830858555485959812455237087472497596230,348932491227475346269392866984326141768,249914984625692740376979460881928427337,20892646864586795759316194190902671780450075600534528195663693,289791501119667565757524818067067639631,12316335194095493571548592510833719936839314028336369895756128832923408563783195338903796450432933,824295518710028449363196910323508669308877032600418405496278597607858633320840953695376792129770048559103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 56519929747481585742877824918421289444731176066860006639289849326556607352313001435051942680620707190301958644046125810299854588944010174094567918533842602930540345172200072986692103449527247950705676214703153103768983955771088740387046694638439891944748216279962155188619724076602473631018454430709194284032188902203789946204675460087659888216421131933907285696743940679840853431399703399788583336598281249980821874984623407104109645709212310505732000342924354056202361499950420182548181730180086541000130499831247765837046667635679746900127688236228658617359592595991179656739770226594739704099077722112268072527865362903294474294244220200703238094585597598063825763811504165132216071999445277995264920413123517780114732847022771785744158085209281148147748160545509782615651158898634432510967090720354075492993925973602828090748036545768717227329952488952308166357962717010117748505959436260971831510458473407740829616349242240133211396584892439539073852027307610055760579956909578116267494554157991424353830391997757625131174152729718873227067586878246306136200202197165773187377348436980853414106569382420479287480665261309482034317408316841667018773887020674889456350100353475034146313983295250429208197016997326627546791507751898257422245489630892390581625306817671937667013899456638174148138316626011130096472373727386853289929239451776193016366968719761616829325832881051069137512716062630444486034918067642706077864984937326235141854576922733143127673047145581023146759752248156913063976951162277831435928114812757844339949289713633403352710009598496190140907593724936626644669654068776013649353902010649505361402645608328682303935530480863833385799014461540736523282997669666222674217595568727118775341462172463617095362196475241177073633048218959200094161508428822383157669017938022090644591572872603409217813211455947823159499252795562416480381454585834841202569612866983850906375020246241820089962495507089231810424234336972279415349921818734313742853040147475859552944751348018480350966533898667431418500922035146607463929454669781982145940315125821818602820418495544928824373451479510489382204541831249700416562130561595955926120474209086027638270731577191798249849971594505071679802894585022496034073450629472410349746601817337012389785200208699474966139106874642456784782372730332105440728383245179063245546523678479969640469845102742482096583170621909815328494208793440470624583239713674269664018242042637948836162794609663482705169453024636530326724662742571001075382656753738490243974694720880583333282236328234115379626210902723758808491595375879364839292885715959472690505599676609558187169392734696209734526441877791380900611239716526030932973438379177853006624876438653733327835185906444846196947952677906251810970525978296946818499947079900645196356405826624769942553029490425788659270216896127061155596068408633438154702945459704550529286360834117424972494836467048585431337922237411225117362783265729762445701180918587540523935652782095949191389041961022742960743187251580053118443493542059513910976925664158626749643945178595096220146828012608740932898459278111755735078668646962995021132876124002028096993734146743942171631148056998380699058022764799395814572356872780985850773211039437425682861294067238016226884461502406332798013154287424278065416616566200150909937557017405660667407722689520323840315617093539563085942732325002777062911533568287708999662637534800140265901934814024956323017121766248174743192466260482081308054018020)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8478229413858326844620077964304799317029447000015013935854321208004995405027782400970823108237315,36347989618888102827630134586546181,289791500624491549748170768529975023626,17841979215916095262810560152958046983281973262,532823310091858198616235805439673579205259035723012111,11196291815866810011968004041531986138970036241,364229080001735171092951002687557998611,229799002986972921189103932040732059037504222851972761761614177790954573142038,1882535147903805908419987975686755660454978922176195524019530865665756609045207063,25962722369331634527283676212893720,40242836260739172444785331632642074,2015865205591647052364411136091317628068429446899275917414993097274631425255118878,2232808278415221456314666215823950860871304531572577022892730768040600677228439937979073697825,3032765284211196106300435016936745108183078,46824871468866824408626832432053080563549678898669022858778558946656655403,30830500683885788242436133570353196,2015838965483252979420170494325955854148586923985504904908794974160318153950861366,229801653796846370264743276915678762586061247679294199893628388128323268909112,204715715923878002532706965746575611964,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953285187,13462201170259309987888758251162808012837767981965888591941,4437049137593412180396773513290,24442999791361091668432706490513462299604686924,26611719850481367339888204340009038,26611719848063515574542745813030992,200728275761249002707384825279825778770,28558900489820572728165960600426579,290370052970161854091564477485846026588871671232436309,3248480404210452950499029424215,281815158975264327168581900465689860184,1125543344016223866223104161066974436410662247804082267,225985959965216787201858560815813761116,2608810260431237726641259186287020928877830080221006296644712836339163783638390879,232625122795270355373558265542070966368,29856905399153564386058177745426530,24503517952944070099240112360855651,85175122133508940499292995526119079468504206339053162094401639,168830211802448827762422994660241086568,417973296122736852437605440536410388471687887093075626328921146630920915392618,3424301613013055331913311648982115379524304829044164427473213800716396,265863855385767855564563582384811284589,281811183622982011441178835392545429614,289786876145964189709578563828674336879,26611719851690145459447255248672880,949763328948496754848995109932250334866506594041214095326174765999822597919732555095165223028615140874360,2308601204166844907717575776044281308125305,32453915510861569230414072198469755,3054543353178562740074770472075605806356605,271179956122065155143330810951489034366,999806703867852355193727687932723007838327865735616639,289786876145964189709578539635391993985,271180767418438420582623332003373389954,318458283744047574052888084259167185444360493181638562797649504414909990017155,112906711155229565046484294556570112137234322364552,249914984595977342550242176875223488650,760349158389143158205301188245617291957037940041357470,1022715410853914653887861551786910190851774829718896552283997591672892642021156720823599470840,1128465245589449590860622746032873566993175355786336613,3343285174035372734047396688169996705545557292688930185273240874785162,32603228752351169565699660148116700795526689084060951812770322416416444048251260836339,2562385147680929485099092147634350571629398382584234583066422204021944251936537167899478651981164094437825422068916787711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2139589912052157932690009724633708641444440163058564684180665264842381711946595891815668498849494502623313803040635788624037180518916148389960525930430565618406602245042269566945854466247381477961994497354676498944399142827141715132563289146130318073178876798491833611449355833336932251601658865018971669104037379542139121986730177325985367378090133386450590983299036688972545751500975517899020406844167933714922530766543324465294694604168243564187866307907453626973881024964259095763765042029360566233440558732585174807146415273642139138536769215655730939902643575062784686356990071563663918474898664142911317129325780709468307737051183322076072656665173680204591810657870839920964376260653296931403745218264668148283883331244784048891655571408296080913674895077895205009867399173630236308566975505998598450737630577302194493458627277231068088278093034179024072557049450487115406611040361498843342160219565938475105731571240898291830080388199731715696712680020818868796069661116331888722722901421481554752484756315050424572572162605011082519077573628218043737058152252454031576248612740357906476366024660447602902721741250789202780108152251441759028303865219923188386464711620247407872706762225555391660621885370924777982228611840838906730118690476763430877798760094511054301535435684955548562733717753157034061273867671433850128813586839093322770684344885040299777930250904440689785956994282077978541751202581074948439804547806753639225327836771629271443327774187394080553303470721254182235337234213551721811359854309377669478772881019952444904366485578079734366075592402896363360236327581953931255224261623326556274533349952286968065115618121479456935656942217483179290187548722428525402996903434286487566936228464794258697852746842544451690907903027566173386791668086395394763874380661892746025133728250363048445390079277932535647784357774802271200346083231189904178582941067463685328151023019994656085224198900658718452389062876231221791230054761152950871580574171064507298100055894999886400877596083001427143841915459758331891172099656525300379628545107392018652837681594560155658723057779441765195635097608054890696952090777433806927856305453035580212606684659695250822471007430088378854163796462791759661157398618197949611391439887341209260645064481459017338074553805944897146004637097569205648572966673315294955600840542666428165600744473175574871206842726975279608012579018311117964905624063781267796115883834626750847098076093032386071501303042361419589165864589379202129518375056020658013570223130290869868222632977512907917475227924092192621317918977375698548629842445126824257166335558825046904898354569374003762009111399459174602525049781269423365008160426237407208678866174080794077457853058957277985561249717970093778308812344535561422268988006114237906561607065999762077180237773201480271741885740478113264669081850647910115068713054222367149933666765853198275484535032092905061158066392073379289544093102294817585242399052432466949693345962128713931576942578320633227425818940859689015454520807443159937)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [343615579333458902830439810956124035612,69453588596506346538930259255200396764830218827564083778154720036045748936754425200840293095630281403,29856905399157844463046439606852290,3248500954916242623680628398791,168166895938199380744525814365227358923,319035328303557555376973274096574274252,249914984595977341221752381781044894413,289791501119667565757524826864502840014,310731423766811961808788175,225985959965216787201858560815813270224,35374374528327423139978554136730322,353595011656118440685056017081438378707,3367464108536527704703445375702,2700649695394602796056607601371762789849825,686091008889889014487266771321653187123939,30507200398628219406300124198640356,307095643360067401065306854,29856945013238511299404872841337576,2983764625483357318853965476566567692901098,19447632862235581270642834838750124726285900523,307102727774482833988262636,3186981885158486521619211353094096834219587425764750521204838450137441152202447603,249914984556359633187377541878862584566,3169277632975053031883506981624,28558870779259187067094208282106617,923213230602298677145461053304424583708854644412107500819152378625,249914984625692740377177623663579241219,2765985240126193174057769307307064041020165,310731423478581585657076486,281811183622982011441178769421579328263,307102136325647616044309256,319035328303557555524547226686250687241,15421794640535475821129804287519793019239623692596422132029541338559419176568110553866,2613537409462743491237397584447516939524875,307100366302907668382489356,33103120987695172142699989531630350,34400779243598298606864944455752463,307099775862982121600981777,3763488853013401896058120706834,200602340649638467309850074452056441200032125426454,484816739863643783375559447,15421794640535475389754200558765667300886473439559654886150006132807360616373912967960,1481077686832242582297137764856648096291609,265866208472098048201201292958958623514,265866208145281879158458834663489674011,265866208135380777285984715885200808732,11330079951509727899125894320906227926481967901,3169272790188116745079097400094,364229079882907434431389871847338547999,180795615781165130528878979239771380512,265866208145285504607391823870806203169,265866208145285501951060677256630770466,265866208145285504607427861463918189347,180795615781165130528878939657352780580,180795615781165130528878979240308382501,1481077684479304749297151660751038913452838,1481077684479304749297151660751033544743719,2177975977126149154066095133882093396302632,1481077684479304748087340397420866311559977,1481077684479304749296266217035495486233386,180795615781165130381305026650094967595,1481077684479304748087340397420871680826156,2177975977045019515651488452186304391158573,1481077684479304748087340397420871680400174,1481077684479304789194360003107633001405231,1481077684479304748087340397420871680269104,180795615781165129495861311112573492017,2177975978505382722511054544020046353013554,30830500683885788242436133569862451,1366734840804053956537292051786639048022836,35374939041074595559646182563781429,3248500958310695756813893376822,2177975978505699635162440073219302025075512,265866208145285503574410193336183298873,43486635129164976250902080594811706,40242836246231177039593454716754747,289791419692917496797961727574533380924,35537188440980157873470171854347070,107068475691693718041896810749940331215242284943227385024715583,11329464629925234794331211850185091446995000128,92815881082066601975278026071634844049097577864001,7405832684533175538882265945816686519834525406558329183042,7405832684533175538882265946113813892141415068894591654723,7405832684533175538882265946113813889927769735859263707972,7405832684533175538882265946113812684838908932753467906885,10544766676114587078988863859841422913843910680896625711942,7405832684533175538882265945806796299917903458316996320071,658281774324868831295830105666548188032952714057150603711544925001,1287211731688925273599216377685689891085294655686056778,3666970733818021175494846775293630853111798197378264109411394165775179,229799997161984319988011093350661754396509984913247374013737730693832623004492,389035874895796473886905487513401546084599933658043460034093160820361828637517,51022130874357525932324882877979783748985337779916458292104632157094550350,1776422701534002237245018702651353993232587822538284711038816559691979549379950065259853749071,2608810272578527027584263306826887319901186152956356862235609806636865549867522897,272559604298733087929022920033475026759471738930072854101632735993816462183671054963317588,2177975974448871086384074403722880487005015,126335463134323460528553693954316294688668509794175734781976737777896194405617284631599960,2015938483476255840686787002671927685773609157018418320343809568476530622177844057,1882446482657338026139178366816057902727097392861312308805524199548304129651743579,10948041832999674270425741702916986979979989762327230306235329915756013791935642272585285040708444,2608810272578527027584263306826886589462621477091987492028889359395787767044741981,41216391921714895419078755432700766,1481077688455003743082400372443058979216224,1224293356030836051881681209298908118926232246072220516,112692759110022704991997990582292823108016517937727807887252326,249914984625687901721933693802707065703,168832483650184955307989907957052545896,229800990986529580770365381228602877635102784476610587877905456693132976200558,310731423766882330552965999,2700649695394573055270453172491188753537904,103906959581522178187631417029448722760470821315240243521292995383488606049793792136150501859522976629,3486190283032686908988200065910,20608839766454406722777650705668983,20771703161649864030567636884462456,20609434039329218375412041507609465,157122845377649535902688900798777274912553754336122,154930592921653181525383373549702742296678530030459,20771703161649863904442656183229308,170161792300233267548738952978619112317,154930503598892994246720468267722222232814323243902,20771703161648830886778927568591743,170161792300232058770637412725340183424,20608839766453373506935746203687809,20771703161648535594745362510715778,168832483650184956931555621013343378307,168827615346981413287110740541158923140,170161792894450531034783500685308533637,20609434039329218357397642998127494,20609315177742633811028386988891015,168832483650184955307989892561742273416,168831509936067656475236610569962199945,20608839757990892805670935092730762,168827615337079103079293005473261755275,1393965402523461400485996148545274001136524,1269190683742618832887963838813784952002787356687211405,168827615346981413287110760334247271310,20609156682731536332827301576121231,168827615366794498249554919916717415312,188904127192401492996079487970615983670563031849873,3486190284213278529707490417556,19224625390311124856475008261132735933263911831,4536115777825301100790985235373,110282351986764267911504552453771767538781922014030621487930287,29856905399157844589162622336015280,310731422901973498257742769,281811183622982011441178789212788628402,307095052920141854283799475,200727545039833596032168967220389944244,307103317637965220652391349,168822341306391234731139029692861914039,2177975977126149154065061881995973748071352,814231067862285567552821423947854570508180523594423229,168829237870412973076763136352337927102,17841979215916095262802097672220744579059030975,1882543291080990700819500394674792970649262626143084066522156972916275259733449691,13462183221194066286242171847730200170996240415365596879837,6228813244119153518723571763990166960690552828405149965278,4660904391052875201643427747785610578879287221192628202128231036401353557425784575074771461227437026463456228,111692885495308318756088301925112090066193627713244110383619046,6228741400350944281640410454312890367849672997039127305195,2562372832299208752480929176821837663067601204491785157707766158629337483668357458321811689115536071228858389861083028472,674824894506403008714969976004327672549310718381072021215820358916780476962608338745939847225638515667444960842750975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 737420503055634035093273877800775607752091219861448031051616818673884365972281253681964066669244863346716834047213935425047693711265302909717376862563689772946313612488047317503572828012767820623621390399926524180407704920442213903899762672121360256857010126502269971615775810454656508713735335782749938035396707210231092091383856160153935904022137049391979545486173202012909554356355505354693742966245595778017542390587172641178663860227318384930336988336833640722715844848799045956386064245886543780490748009975341332034385810119109623070641061459983601673023491459646243434855390502321759506193312162711897920135127424206836531383268635822175117119815462490240993026296137215067006690459461711265224424356729347950703234541885511544472415281327876581332007759691207071501297873513749669636752315906736290021401714412362535512584750675716025389919251904045972186185025375371370483559923325963777589383325943071979731939679124066748828645146660738713987812772041462026304255151495985992403797622187448421052633393068525459490847636277533370446806264322885443532884809613840112330464101293278680072432248292899828619390613198860100137523913153449374308107662520061418185448385238147289929830138312943339050097782716641756567101077581045189364283453052209422661426587300542495517138933850157034773728931520023371876211953371733236203929195651145081944203241742397827293280100554296772896007659082382682393169983961189724219008096766037569640258607980792715753793226533656756196442761491959583631726282084119974857386302797179385565256022179926044801585723464192321850697510016837866150649565905082099198367064352498151800193342229721674947261595789723476804057583612755868420890331629896631095950652657451307425831687283876924059208610952745390919700728578844100682113833543490672404931986985086156732792851263262962107901724960125792611443623346744896596591883219123631824947290925425446736186387512360542007101520285011446585138460905363301410534969043136679826323788419265105790339766353672838072520444815114938153887831661610966075657233285162504890202803214033161726034275647324788110617786768758174722010780887336074309318606314871525525104558262288618183630477335552934155346059981042386308723861366923899340363319439123884923403961018662482686899349517483050087195236501280373628578486488424269341277136769147216459807239168533256351277258007669309987473930593171273369095624977699242779740291152206492727898418148260798017605376086715282728531471667169616510513549150607624571815363316137532767064069440551000715448420053136251283274720386363825944082852446955009026875313834028132739137886165651110851749857720491722446526996688989656733202633562972382990921000869206129380276296768264113691234520103833872374190997585841745537020733440485426017001504085604522535236637031954717765437085529226764434541852628346390906708561987215644662215295127717037391227049411837100368696845686261143467853787565694262095687155103874129253341648641364693815795046578583830007087710429734217246852484544137221153827250410673377944361421726276713945020296818281522021587569047955953924834102144635120226864512973725754242898455669461800165733444288181595018548815537993620438899597119195140125457630617566496616271004475986497363383158663811368295684073886578845210508186906530182972921535631598481244807373694562068392869816506168952561750358613725629134871907003749747246647056450233454568736003707602134498214904827587272586624871393823686347392152111803216862522260184220701136405897304121252576898522805148337878384719614634880316051920355108898944442862802187899789944)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [168831427825898514647701452309843581980,8478221264221176594915330733696484286934866165793657186421011811390919651627251375702654993931599,17841979204620172337252385885383112111459671377,20608195960244572075518170858790227,168825992159932977289641647120147553620,5070913132336810586925625679189,5070913132336810622118587702614,4952060006904763897976054521175,2613538739745424586424671165069570049711448,307103317926195596804103513,307103318178397175936851290,20608176126610970003109259564555611,20608176126610970003109259027684700,307099775971068512657874269,337644682632591943587376195696091602270,20609315139055679273643163684576607,307104203622125908134862176,20608176126610970003109259566521698,168822178918339627212551459005925432676,20608195960244572039478378723548517,168822341306391234731139031891885170022,168822178997567789726689678217716964711,168822341306391234731301172474392517992,168822179037210885203546641310210334057,337644520244546377302857073484476849514,159315008614364776814984670153079013907062977076587,168822178997576255454522366924131933548,356253711046496156823147070469241380205,353595255054926325077339456348680691054,168822341306396070434579637587354885487,11329464651862040796722559411034176113771355504,3424326295380596937327513257248379833487334138752401434871105872338289,356918325044291887705864444377319972210,354259869052722055960056830256759283059,343626045086442728976826373774516526452,346284501078012560722633987895077215605,168822341306396070434471533604112440694,2765985240126193188564879142682614137494903,6228813206115516428318190507457458707338423374938097655160,447628263405520163024273244436256915273840471517832695290337009017,20608176126612298294796551163485562,20608176126610527281251490535316859,168822178829197067003466924690212298108,20608176152003281885196365321379197,2896652329409956463497373729284106960838014,30039824221813728652546385638628707775939899111354475306075833182441282944,168829724915679613270423971034602806657,11062503686205093260427672151650747020260318594,168831509619144126085694642133030280579,168822341306391234731265126079012576644,92810974406265792807620504000558279676325139684741,1101573981061004984466064551083386767594781911389019526,2896652329409956463497078617407724090105223,2902096847280285339061036495735504072973704,20608176147159314411360626599271817,20609315139055531699690574008163723,168831509619130825835247166616778972556,20608176152002101293577846396034445,20608195960244572021466178969312654,2700649695394573077033331588895350665911695,229800991148312301051658964156659840981027527783308705021558089090431191489936,1776422701533987408619817631876237446643327467395971424409128510559236831975323575504788888977,1559526750019393195851834950636048182742323980616703378,13069882286583705815648603952670397289410713392075977629075,20608176126610822411142259299360148,168822179037210885203402519521574821269,310731422901973498258267542,56100818633011895472536617393752371949577547802637372207594875660151954839,24978217692742880709560861896903224928812015000,2896652329410025792974539155303876848065945,337644682632554458769553936689547058586,20608641670655512716736332339748251,2765985240126113960406054371378305211178396,760307501042462914639459527770323053570053829772287389,20609156686355804385855452085624222,1108273905010098151255458798032392641129085249384860256741675667137697309859453717604345159072,229790830402507083268942671727552591889209152477005361205084675974631774068129,447628265661634998535138691523271717266703780029957196423369072034,126335341695266612183606544043328012585928747808129473388852117036609791485834720037674403,2858540704314920295521563594454186348060068,168822179037210885203492598114681888165,417983469899142690917182318765521688584947288761849536179060448678,20608176147164922671962984215223719,318458285226870975046907141946641429377749447563490318663627217832869781151144,6228195308377508473410234038841919721873946309271094699487036656852393,6228439051099045391908450788205169350808774122068548623786,168822178997576255454540394531813334443,20608176126610822429156669351271852,168822178997572628824655490022377692589,318458285226870975046907141946641518499061808929830122702747269038973705625006,2896652339551280122075861096601759134064047,2858540704314405215737724545984237741907376,20608176147161528218829850950245809,11330090839215835893551673057270585455581994418,2814984561349040183077550967537661593591219,20608176147159314357288842963197364,20608176152002101293575647372778933,1382991290510552544545243182284752110558646,168831509619130825835373284998531390903,2765985240126193201867785885317729525571000,106867608747449502780196842095156657770543639891934544605027780,168822178829195858077647310058621738437,760307502113160066226156353838544343637126606863048134,168822178997587132539803512284512263624,2373978620878337134093578024580367381044682,168831509619151379788204296896264412620,307072276341505402812899536888387739087,168831509619130825835247124834797264336,225985959965216787201858571810929548754,126335341695266614392866410977408346528857240313527581853938251802648145541880877020192211,3486190280671287468380836634069,168822178997576255454540381320225463766,20609156682730503170982401571429847,168822178829195858077521198273939086808,244587769029901062874294101387013299673,11330145284391541100446765688493850677848972764,1382991290672593887100796952488782535892446,2308629782568754283409138409910422914473439,51026438131742700660027632832554416078606611617535258913545696,2608793977168688776775530272678195128894603353964646704431082890778589634800754148,318456296432045259344935449052938759519124610990533406919774759222530589957609,33999951886831633572201980812603896105277552433298840002443284117222269499097474145778,210880473965687496742232395305518670394619360164495778171178469507192471957230645952126453,10691449243701045102057919208146270109123060279949664984567,20608354416571813961219041644518904,20608988302330026630411814737288697,20608988302327370299265200561855994,20608988302330026666449407849274875,20608354416571813961179459225918972,168825992318389304531473313592840035837,20608354416571813961219042181520894,168823639380556304545369207983657197055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2710389885817552213605435614583016054832540476080025419831339346191425954011980702953450136009453590730589535652998614930356892293265056918769567381699254708256451977060991504986853933034812583314256279207054588632597570379926208145698667517833316553326766876816867067623960645899411783298254330252649087159271043144405804713429972587643124463745492744280477243332111608873381354262469422181853745353320729216888837320861103489240873394417355597827114988538894440817859859570635032983130403160902316555758947633119753545999526272406677778681747160989568590377685503607066804111975733151016733304318381253091826902211150893720702440172108841325735334135858020103904101195936527965866521364756034088333953495905413079151947850850090937897097719270702635711641929420977243206145336383342839394743828418592480609786605492433428732910684109632535095495200505850087584254714705898015371734119467100624190964778352311052245289593918323269433700674761076846447371134033414934206426952013579470644879866334657694031753651551925788343882760195289646725352936265329376935673113030422305548409224176900146161440071788056954070624120523754917678096305452770745789892881126655511830411553056837544202786823711945686159716651993760202450304991006595899816001311870138450162929203486872927800260930653963387107782824747821287327828758302119980042345304859409435614713935461388265799078133622807746145164659670716265188345072528380849996284136569850623680283106700808375315262690328621142426517262335216426326057230674310096625583625904450877716825652703921809878703257486071578416104682008703708022733772146454754273280673024934185003472061078431194277926184522439546012128320098371562276819312238578931212206466916083547930414991685920305001641235256295784267697847331583884785675639248448911255384445560679046436226482009535439635500826868516657004311805399030832850524985921729549161677890313397396543219739736968316314577682299149237133542886474309763622467124034050436615207676217963483683250973175727964330761474031692525250252232062774056339673366016590020002500929289432677045120777114430607502970985256394978674001725905037275449419426528325620009227380192992136811665453656703383415613853421028536940522793880008687954796111955302133195516309873426220600133864318464332682751267077522647152897757184735548979952681160857728354519893430130470770341869170075758360620696122317725023478757798469242378724628372020791377587471763663542984048429991296585565119607850902141134976205521817176127777456607033069268429285384258753312789146922385514451273314560858042333273953584672762335874704398311703637285769052159894497603799498067913760625708903375495829349548040774662242111927078301035400490739417676213502037065843459798313136630498384294669901095478434251223979970005526034757181592434449494466998845842813297204216196694200817954817300130364661547575550097077842689637927008204489375906774337692130784624482177351684300351623591467526793549349118480419719551663692786188192870018829996682754611655132929045815515365963047749706341740448852048268275613931488343843635888165489479277431149263910960410261003098603811763899529134402943450931489590649552127544406858704623997092432271345161973702357624020536281263239183518758595585181139698377073782192867468645955993345793462317308940748233263721312812356951987485533497458078346282208190400180)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [168823639380556304545369207978288487936,168828832142987900497646318776842984961,904025729798185970027545022514633017505628662603914754,20609315114873620439880902889709060,904025729798185970027545319642005324395290998866386438,904025729798185970027545319642003110749957963538439687,51023814152119558121626780657577918536316065498972459515354632,47489730792618483418927881096530847956445424791494684233143709978522426889,904025729798185970027545319640798021889154857742638602,20608978397602705223303829131894283,20608522789722129748998013470514701,168823639380555094734105877811055304206,168823639380556303659925492440229977615,1287149617869344158730747443417818975713180768883187216,20608344526356472095756889830596113,20608354416571666387266451968106002,168823639380555094734105877816424570387,904025729798185970027545012624413100883680421271051796,168828751013349485890964622987837840917,168823639380555094734105877816424144406,1383022528828856267482584420665419450555927,168823639380596201753711564577745149464,168823639380555094734105877816424013337,20608354416570780943550914446630426,126333884137720325424343537690921517086443230590936395615262688913882788198549440576986651,51026070266955068987073867672379911399624577623473592547417628,168830211376556345457056456729799695901,168830211693468996842585655985471757854,38874059575329553734849660253397373836127152463145649909469842115137740319,1383045793158508087451970493742538407583265,20608988302328993648781280114384418,38874059575329553734849660253486495148488518802949689029521048219062214179,168826154864920218476916159563933687332,168827615079550089794080900003722960421,1383045795673824023811267264422906675338790,168828832142987899464394432657194753575,2991152096371856379651057458730,28050638476868540315482755202843135271966419922066824855379413864024219182,11329720558159832536891078458648250420499291699,5716005686837262433971975089512894176533363636137919216295926349372981,28558900489820572638091769029828151,1383003253805685599427599785564155706351160,28050638476874767445624500339268358401834446871975773779973596483919388217,20609265654088610887256146398322235,444337255002009573680537873754607814501278412123529178248613305920,20608176147166398015112732627443265,307098003750571934491221570,11329720558159832536898331718183812847806684739,233954513070112541326087055182798888516,73925378615660127528759619792002193529455847351749177464069701,86383317097998951235527954462161175635308213525478500482686537,168829724915638504922364432193813880394,3005542694289365975941809600739258006445643,168823639380555094734430141391131549265,5397725662351834653604645379667,126335341695266617816132598985527985096500898106277317243090900436472433525166688918675028,168823639380576856284626920254334049879,1652314571100153156626072829716925319821062254979063384,11330090806646666723923756874959928113936997977,760274131675269776124649911155910727638004873588576016690848210525,1548273669887866940773448538241623000754780704523189528254596454762907711979102385015298825825,15421349931964539045826902654367948262288727942483250886652685149948622702820248886895,901787523482329777652721008407685687136652964598329464108174122608,20771703219685387786538046751448689,20609315193465016064791218317368946,168831510064860572209565919847842717299,20771703219685386651492388765572724,170161792775655441568512045376944348789,170161792775662692467098586537817153142,10397216089820727174289994217216652593629697473215911435895,157122756103915931353818817288760485625712011026040,170161792775655438912180898762768916089,20771703219680811895052478466891386,20771703219684059116484613705244283,170161792775660278305690877553444593276,20609315186207180475580648375328381,170161792775655441568494030978434866814,170161792775659068346529342227950280319,168831510035150011266716793250263735936,168831510005409225112287912676227423873,168831510005430987990704316838139797122,170161792775660274763591760633602711171,168822178829197065232363232871051665029,1269190683742656950494584964961067833105768847622020744,229802647837034991230878266182569163730714674717348108209184594328104882937718,15603942055027300769150710846676164996333665999334092802786568117008041177693165461388,3061398316427363569393239190521841335419552234601560234082125638734142667950529953816354491211871378879872375726805440355897039757229,38182514126311106757659423683768208245097523181142003237056111265326348564792913016866165545119454452618969063399,29064522869176641378273430866728598543119642654188624558482451810346113050003141171309022592390670758059533273483971675889350990180070900212330983040897224371113629843556769791]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11780446096085392601315860007185617185784181389508314457007463926499354513595798924632822803551380774123482315841085391240637443015929577330184790680976703551341899047817003300568426190331027728278202126617712472186440575868108808677572862423686434554650063782453148536743268901790237218753656441732650699863358777787558702871335630029932745975817840284043504380622800479546833000102485513714969213822443612437090089628985234978293731417923511977364234835006522481659520574243784584458470736533499192662024007696511719764107466708226862099626910055591326899618348464292091942365591302666973242703752523981332122900467447503843609789167490034867202291656066558554560192599325625655156619924362107836205388999299824683107011989439036667928550937113900157670966202334909616273097260479449690184503606013716506519735900610883393394605215446588042808409573759068011995632120449649429740213832877236226709816200209642533593397315420485190111070302097565699404395983814412240144498818792606861751027606534478856410626666808174939336249972207567962250567199659218783981451111664642172725555780453340607296722325299807009235434195230415968452216611740144339789005673056521227478989297655466066946247472776271048023418554009751490141226139512728801166656643334238819184089165542622350532980295409924880835545076254637432970539648096242406765561228517732573424636481435764971082186881155822904073582260767848748407977438002119041979109760945328190440846860597038459416029006135866685699087522202731599527120330180825770045806243556543433366024330441795106587195743767315055839065447882200607767906320569626414039760833148357543707888380454239054656211373839316100142421588848337421462361398425914919442269796534535679013113589197208729418439411669872158046901952036216815462046244802522771363531347997824606893986973343358667264004185226511870024265149414777585162997073714228675423781716692002230954781216293208881438784032051220139550728204841934890279905043869412585942526765971137127713348228708819575483598555771053107775473385535103770626800645641352337300012469030720214379597696598558324586710990090838967023387953617666803462019106769347513512955981380689511636738597027860504938579389898085799748344084460636307567505797033281363823910180235212552659367314019087019414629892615564713825567437188374799812509599984635739358429353264627387139540688646264105680944234115014064235873635161527771129831469017755092220290544247169142509041481721363477639028441221168706231524853111117451523779754166656487667904493758770740541141724565516211344656523142392813043999313526365348464192405249893029402098911821372301720946809442256906247318003297837668233037660515361387962592808475956003535951159649693239915354367755293937242708333804174241254132297089959899797532913694935087994927126058412806252886730165520424802562180989916776013677283153922009276641776889107888010995130421063574912633554481020414546512139086488811844385391417170416704560023980953015215611124870940081698341944619539128885465863494025723164270150976514785722956083570578659397796472798280231507684023775312404819957367928111236772985093977728037974220629503134)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8478221264221176669031315427928479120666880531570942160019020303967382295232663455854516076912949,4697654129345448982789963189137468913925931023578912509175610656708238655059158706342402254041898862193516997,1034864883953570004538049822877264579580603706125875139562154022129332007064814656789800606875520870752745,236822600508292178372004407186032128028105742791510965928653804631689751588194896921557193568299883801195022256568987723004486175517979669336582474821315434589785793023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 30740208590042616469298246790477232956311659012742899163380505947362508739465735218354208800029776198862826750334554304606506059389419791992428138122096324817505941192672289209612068517120395627050098682528187329719485158923692066183769019279966511211916746023492304331892738234402192552891843322229429466115976121296866395563663530966343842176780288138771390766307489987573875734222789079340220783598238335479746510150045759608833789785384697112476287462733680802962042282202493280434156486156585377808129317660200626811438914216054101328009012071502194743776420301203185490241193074362387356905641534881944340735047789664569446691172260537474855697744883442113930300067842340474122250659476145388595655853521699775973360264912176506621456660863881870393672254593006896888590207563834589078724112649728953890659438653195397208009170832293895120518018746947675782223049470406246850424026612278652833233815631900051858226640963442643164065064982662035699423079680085210570156934861376371489909708162846312355236477581052116920149802056681805071537355517685441652298153831302588606363377804823074170692860106674792394422285338773618874575397158756859732199455647181699922017067401930053270252359224114044021007985894286258415928122490014470939011980957429033158466832621177636717100645736196096003015665316971525247537661384363264449758754227294959332085877123097673918633683635828262213418892788666461323457954144321362376875493046353312805364786692952062257872876853395349236836372437159129294678140560102584531025632976566686542900732876479804709429934069430423709981235136618134213752001390706704226049479362810104431822805654451438152296161091909098609603641623846990399726787872264635430521323900657964137872002366716103071597702711772918941701725067056610317157134761832886672828607088411434887715464951738338666900317803140974982001939509787583316643979403301643697994976754160995103690875756976246508767725569405090015254947601987381942059871031326645554092427398749379193406146293777521763906102247060086935536517820810520710794673577502917842851526219824641203830073683718149517311141631953814466516095838487221470548284177015280146964568999610533333367194931460328828815462965406622166328818198625992436514749171913677158252325309306487728158191524842860322191594892449661902233264142717037703486986571550658365526500112897244917299684651603789652632415883289257568613396954826914446095449260646982831966907973256357278794652036745516635323285260271786757269875355639730449752002416246418605280083433539822014029685595141483767548483281540677472388399494260719552845132777873741513008531327236689537893689417562641273241252114790368043566513224835524826089841211711229223945180011449928211133975070725008545963944005075964)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [126335341695266614392866424142248617405630575838692795437557142772276857108525578469876497,20608651522178586121360400470975251,3644641772358009209633389454101,5122600516453381915376761631041851074037276314883021839725843607528217,38182514126314935581268685509069131489741998259019017745784743258003042321800815056282794394116156057395015033681,29856905399157844030683277823615826,92810431747910448075443638379515761686616674368230471275782995,131249596561010617114244496322236545063557646582424705238256159508338711533076590056083658854644851550,30830530399284352993549892046988128,14352890430436341528058529094229546694124102659523808753166699199149597557701795880608113431421793,168825992566018426640774072461964092260,20609315186202458072965614733239141,170161792775662687892251909695341994854,307102727269976308743283560,1383045129923991381672505424235415378338665,168831510005392297199262103921676985194,110884953822210905592935189087677166392916483675032524891235181,36672904358092898409111822608212847,307100366086734873920676720,168831510005430982825489772055267517298,13438208028543503400743890942486418911344280348730594894707,47489730792618483247261438467350201441108339008219212921851420187151442804,2765985240126193182518036291205435040899958,20609265654096875280908301063562103,168831347785746478041914672827089691512,168828832479714846656648824990246380409,168831509421055582518142249014265389947,168831509936043475892304505995834958716,213864413354496201652326244253203468224740920437749994921379391129264870580877761702142851,168830211376556344424038788602064806789,2613538739745424575543157350299834285171590,15421705701355543651226090589294506924911941295910333398206242016145623724023129449359,87990549372423054103076136395198756117544920600965934763910034,1383067725339586233778243746635735798129592,8478221264222026838672340239236758567081847595674847226855481744492085600149894269348972419195897,3231292259952629467000667392008381960339982145593853399059653897568019088195986430,20608344531193800092852165108343807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1374133188996840811478573707771640837511458346989811376172178687365858378879285661810719710429844054987396403120245090865043308975251328695016685780589648194688026758326534251484849967593223507458569463527759830289502160532691114673650021439197564356665993012381181714151779620956948110474875345829306499075080953664503061916361362146485951056240010473214588028347644892364732799756570339873730474905119884782982729062109592719946943272850897022598521728100491071631942767001590719923203394837249295288382393446879996030432787224995992156030002291128343984250286799603416389198800211450698089605937628165956939535385676790161419552542842566963967575806201744398179868695422849902738015055346324892889384297930360905415632375551589851068032496396692544642723169817094384197384242904450420960276891300832659972625560263982174768904797130554621992032099151752637240873399095281970220576723498518121463933915661765147460102886209657938656133864734171553365159413310621077902057597973548648131216872960681997378998890751581169170931738741735899073960608867383109636579047233509480628917459638689718786271610662862308175824780184620898138766511685759909463721495704746476996726444731578319804693782215053740539388603558795139534135872898414560150013024209277541119435537775576515552489848409329295192595094933267417850311357349711836442404482808251614361162159254784913036717350760821450115976750788847196503863348206797235038517478079372088604428209895523029752694383654496830119945158561515571031872484242199911989833429369409467970470963742276003650585047406384512384016355197144908407596003250747657045966995602457879936201369134573383882739266478087594727245273743704737254532973028689697391509576762352422929580586170082555691730505330415239928536546638556611360680182551721677368005916663861610936570864285749836503380588166248931353809007348957666960461868383852555310626161761925187106879073403855693107544827735041806577378715942687114339326629601992850024088140676495523764229688227103560520755140784213066183850248227687305387395171438257987408405900612519093532571875471228786443351643591528922352052254527203247678097347388414380308947609537084533830657120275768485038011105841675521540532651388498231819874330218596149605491264266380545492064079724313488837487710388507325685332885227712063570242628693748358069903381085935515627011934044180865246742205415196575786649371408336281664879041858405546863951584446111550888746074091030452556423182410574107052686447669128392600277792384942105925340708328718623117131070592337950601940428689334957987776267552594935466095681335836887692239375984425594226956013932963825218999442969875505950563766218233455215176960553361699453079840371807730368211574428882212083413109681231028013821933881869936934637367575325812351556873291773268271721876599901751899910671138901452622955535680731548694924468171019547937320580979240632918084563302171362724204)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1383061744300412747544644230631705923560448,168831104169051469424898475055798166530,10544329670682908706147159951318588246891424551708488377411,168823639380576855398876926950896968801,38182514126314935581268685509069131489741998259019017745784743258003042321800815056154048630030476508805506114658,1034939119167727885580119658109955879770733349081402249372006805469542849748833750414123967627,26470746197152100017197647654666130333874688694735871802760749119195873554641819673742,20122250105261290923157007746737297,168823639380556299970306422137990259862,341258444480331113908113418973770345766718793479988376,1034939119167727885576696391921947760132165710173712844747591055419346338017473138399119516834,35618426992724137782085110026151076,11419364606054005523304158467867136449125688489,581529036347038422503892140,229801322539978379774482408006407423574307069859143651003844393282345493734575,1383067729396068154509758603220688309101744,11329562655177312552502568871970011244117894324,92815881082066601975278032118034829553319568352437,1704302915718581947669957877575679968650422,213874733901565395713724629494988123984994033865985403417837988090891269973292189387859128,168822178829195858077521198276355007676,69453588596506843862099965560663231152480831265918989101020248507080826506797583803074040055478723880,69453588596506843862099963750969936330298583318881199831966945089314503433304923621285063778629690766,51026437838375472404075671538199387409308364775114167736935827,20991059129802324648701861855443043711164157817868626659694763092456679558023351158265077774517696529617485585994064095978915,2373962006664363234910642633450767718688164,69453588596506843862099963750969936330298583318881199832234662922054285611311660520431222282529121723,1463491582108527875657230391131701004107837777039277572664709468328153159583761979158226871635713937182410264184361505229059633958387605213128145,70273907742692782854908010536208708541820306112353176092860480435876524124231247320084626894743512549,5753750244576571740920117693283285477278677804285582045466540121300186346274786344776921573181934015507118864371580453608586089892930514042445716365730582432078305381670739273138391670916454317865596277334582783]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1118577958853081349450659468395826608103238269917050144916931613754101660219115126152705170621080853176061979593577309278518044346250732638776371780205723290856302708528966882631653944517552160691705279652587987491910362999490644490439170802867664643313181700864086815014468610638054857831493201031661746934567156607891910289585342465016531051845515981746659220775432409619377703961314095653384379459054358213227227133279163457812611241465167974799498449789722944486961084876424700961530945715969129912084597665420637595664605904461656371730148281265165241480249789977272409096562649909080403940652572546909554246455966581200161653953015384161297359615925238322730005303184627001654657990223213077111593069357540348111980275199554598939771313881329941827150187797070322771360880848392384731472481620298272428256772275236338633924118124281783030510518846193256017643774409793805492938315597768578248903465077142801641217731948355092273179813278073436435536822511304347332842561914383682445377004601947036212580690390390607790034469619006825719531187136061952438272728960374609753057890910359322038419371703488931079042698173547359512771784996489367626292226527788315571476476360067697882705703501980897462105076278261159143044909826759816433759188034502765614925867790394387683735774849943997894744649560079292798796190680274172188106372467732693386893833464221271985329172889254124570661131852853663431214571384622557845863665626805145946943065711732435665128950055171673744694659155150127498381799955127575623172820655861620264689079749569344923196855292568637683985246109739580092938440206890079712801228356603338433229837058885012122509081939348070617181353622627106775384695118612529340320261157658434150218355252059205643164226708249917520109620865574015406658967435508512453217099174512800091168311415494019304182126152536957674017400956796839871813544255887518670358524391780559225868597941028145851293078290361474361004332289297619030690817828086151241998806777239705890282625339489365919131820123021177985423948636687007743730359938299784330349483947029130514239022933874288294755790239647070747079980438413442727680858020891857951203343014280415848501946300571919432997470948556220340209620830019918902903609785188334093925167975020875523209498706731414809947403475907741657412721222522051223706212371508028175996166522991280328094710610322154828078498360274448880649545984882382234500333969119246984177618780120006770239470596222594151981511475939062009661437292903826147850188395874483868870798754910652716490991705142710796092122346384374558797456935622408785891980897994889064459892082940811346821299902336792075967815462181234883934490834697345308235558017994678405178064839748458312786730084079808638218769360303664524120171694465198149426525098546241293271436166757482186536359845569697473684717029163244006965908977378650809844293138066876527901879039327902163909103374)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1034939119167727885575591977700143103753009189946669337629779111650069735092578948764944934777,1436808116996639932678377704803889676213241953867147132,8478221264222026838656056976714727508597978533688621597982245065270355832754297302777051381606373,9321347339181433207251296991408215878933292074484951795116234170668862464917227275306289404512617730861541375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 194851649632146595377449934719476625164673774525214490537595718567269980257011771237772592292059984182827643154607833133490295214094207779761240530329948363016965699371964226175537167699946840716889693901417207837154765605432808103501469521542490742397251106310673570974616971623602080892571508603440396521877868387635497760700250847102555544820751413613636635769936265492604845596259777925652872092098994826574586236532742421669347081415058138749741978944447634255633399451671333792548834964892237040234603670820514839998264189924197028587450687581581449936111035853343510581661567277220619288412385643502501019914114005763866889904632308908174283750689896478484210794533980963200490735379557151384338366095517073533531257697145519175809865224940078576365422123978983024820873183487681982299795673940352916858103937040966288562270620537014283548290735549419410549321721709435160549881108838023597406704338659526756287611542746057016631128970813511216747902939879114683332636890020801492662914233772160419901988165333488547423665217822323720770262983381417805426747855123308982900129855465268186064922029486983833012305222174886821740498644239017454087355587978145529203143508336187830718101156340077067800316990466705512787832316019932793535302008203797122410494084034917123091041486868291099413514991887531638596018608653732767229142272658448267054323660344246253054087667996727539375050778383571300123537920106620285973950220518733302916743427453536430705484238133521177962801723777841140051107890962718307485829938654167150908636412146958480785275269896134163089023761696662005574921911564902580810603731395768184825614674952463242754162603136774307916282444161117756891443506791524853863358427811955700126353642165378106835135306236785246592138414589158761175401065930586065996636200199493050800673111879580610063575536516934297508606864305743211112065666245695232497774892500763615654555278804811558321114949398971612592699223193029015583833685849087534611395671329864031631816595633163169793926176612475195880008338636597867076278975880956699752811323004165553774975360406398128853422623716956591672247560344249995742221097543600093688316049343248087510341305088989390344742198677510094735402641447049120948222030937258522611651615072264113258845843489036134589473604681241297082018442321585852421192273113313995149376035479693131618125381821350761454293031178450304236898476080740718023399976294852780973002825224866378425789065180102479381345257786075763213668791772966878111355875808079491191675021055432532988162250854702951416544080796132318945605075829539334645914344060612156444644755246689897851610982933235986204858101306910401152523368341540012592919059698186293238599169701357331605356796)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126335341695279282907176755090349499969849754632150879390291714595789728528615121392609347,114008457176463619375467602817140995909171414837317,310731421695004396854716487,20609315139056564915545672649680968,1383045792915356872412319192468490000836681,1383074375536047079089123122225202581612619,1383022529072245182725961725909210256091212,204721720061820352868215531095091456079,766340586537159186967985028955091960171268322354276433,54240387573487496787175033417310524231113087417403203377014867,11330063608650708248935306654763317150599227476,625317445856125722091889847539288461186190956406618870320172705880,530755921008999692014397531,86379222260934291520737352764684893609962014912377655521454174,13738642116662367572821943009013014613543495778,1382992619981996676700365119496604732663907,168831510035150011414290750250604767333,307100366339009033705826406,307100071046988666277144680,307102432374442046198851689,4734189810298395324030925645930,307100366339140975101159531,307102727810516029052233836,36672854840491326939714692990675053,307102727810647970447566958,2613537408164619761419970901333155240159343,24978217690749606712485284154721715538807433329,307072276311779122291449586858930350194,175391526543324977234647326194832509725482944964723,37159692092102476149758077212010612,1955782338765477795179624881214126502516203159441376172883555711429411199397375171586256447607,92003431775233025965426802399833835068175956007729724504057976,168829805926434679446998335178805782649,11329992833241945589760149939976652328700192890,1366734840804053956536848591323131523082363,1383053106914905515314824653707385620572284,86383317089018388781880943717996020802930371140545404380391549,170161792775659068345970889264468535422,2613538739745424586424669705898880387131519,157122756103888014969590537682180779094699573520513,26106495770812524453971535795722565573371125474568223695197797375535615875909251639426,168827615198411680364168995834197190787,168831347785736806191627060908921333892,213874733901565395713724609746924739031323162552424662009950183209964766799120429269395589,2896652329409956461077898758517983196293255,28558900523671823951052873730107528,307103758846492565115545737,18418250380649432011517205115316365,2945652997467624448927267828742952896112782,168825992318389308811622370443855866000,103904689899707240451440456637029212176037475983427935785154210379100003588357750528758637904653297820,3424286800458638127568761683660919983916167829613756694362945146497182,168822178829195858077647310061037660320,15421720514597469222503017910616092812891377612854079665004454443210128686728627628210,8807984407173059358996600100171898412896914203104395809414330050217108286120879382620790891181122380142749881,73925378615669263341387642594381321780655113809819548853381314,417983469629372592814486718853191752170834344005616771186684963015,126335341695266613288560035544250989899501635334116489829464556621230347283841648825575624,168826803902016653964723300300637022411,168832077397797137988987155898054781134,20609384462480392776744123673127119,168831509619142915684027311861402118354,168831509619142915979247369193332287699,168830211346840948811235116390183086294,6972925703441626839278973501759065618067230423909092581274579588767569817858632783696705009289843411632892124,291121297052634362819298852680461297886,291121296498029971516866750780102519007,291121297052634362819298826292182231264,6228813226941959361785252509356482359610189219539548481761,211367616681540250388628359934521485539,50422168818396074357319904919828996987093612750755280673941732,33999951886831633801364819497644424054291312252625412831214020336162893517670870952165,1034939119167624096059000333703184117057478780004197757134115236097404532556351863752386259259,47489730792607435352041740905450259013621108368241958061298099685963344190,1034939119167624096059221243529212215133123660094393023904049430694451338180079198159358765488,8478221264221176661620620833262767292561409575060545569546313477699512784351243278893122328832473,2562385147680690862689065336553372273120789500107834404552196977487494546129905621373416841915266867535062139131910007263,2562385147680690862689065336553372273120789500107834660676627231339974766845000115021180285732386357990588734850319100388,51026437784498310580717238552520816167949590297329421829384677,1034939119167720474881880789463635995209968633920566728350762214406113864932579087704003815910,1600855086957507636150819664856911783766503,568963797782527006028156021722657581101321055984739586210748141095390787021754025430342656543912410327551]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 799230505923424049151039627111994940253148165987248008834582293917813585605439865768451091313010735494293871899028606858506071924059361338684087125771753407236722091996077943859844579608979185696834515869368103078104813388691855907116997937343035527286701984326195406520149802882871506455685009454736713398337545246813303810426101009956334981251957276112466179407280554638282555534829600496780382025691342428698539335417579750744779382497739542079872173775082115674913615870490428641221437422068539472217373508424705343242396421597249713410551710954639813002964848314094691130743393804831377241317455299881530182911568198725284065853331570630461117016897377929882524931959779702204954696331286973942005653432620112435924378678107923462243083613170832483575119643971598987228972343615668843558406152557153706537606064178787378712176222514640420130388340153729911127262007652818556089952682708895642916307340190002661264939939143289314223210732156268228579323113019291815462171679801652192982866252025020445625973800668230466433645683559608501574695943873744658828432132627931372440141716145290785305618640776758921610366705401334195185567283966899552760297532612599250457529369428624644752286725943019217618342930993344095127120514750149967489167399957829014142185830943144233528527141451084894547068799878278803898929962940627768314219341906970414745457367530426532003038873822373275389615703685420206956595171597323565854335875048187584521757867993039121093992093091863335778375553348129528758433772757245789386297430806432848709069724710291636670339414210145257584925743849919406496217795880534314275865742646937819197732956941466252148932811042500009554592740836818883694089077633128123016543646811596851479598185575398232520334493128975365193240442990948499260468838648361685515395579771614803697609827940823324069130871427077172329163140001547992779062674021930023575641030737028379553594248265536734808179102556663029166392866622985263851766185567462030007261600793741340660874051126950234620671379538272479601262260436259931553026871056805794207433764148673638789549988819090822851691415651081186262694439676686244879784997678771084577785977278831195347251913812239199342910656605963147810027748379332162020539604160844565575729866856218225802859923710252884060387562211834777241499549760870541711065019361976479521203860364739305221683471403222854077388762382391647341222780882624807422703875634585799361409566143554882264073619808257645974123667663591185190463225511743426255734155039529045284901579492939681917305117968844032642181086040695360959412772470686556039332472815729652328315856297426404013037154590143601052102648303309213457211006803686806388130287778586487274722432977840876230478041470081774692433526188600101943592677500141539488231076190620300687316078420321796437577784098773746903899268596510951862814622861886873505586115339005510403291618502267369119936643218664892176937269430013778295894664490221451944270769569761033494356359892478054065194499335700357308503656932094337500621288700145053929429942428197584881155476055852967928349792674509736993218111371050780070239552634327504817507044734538030181573097256061224003706979515625968080951088643669559842444105111241143799958134115506610133677473401195439814056350250830655942535529665069)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341695266613288452189172751967372337013270020464042075612164459827329406823328492364,10080223764867015636434416023464348139205027839317109226573094636660212409186719769581646694689619,20121873690489546933521871471684437,8477785277842613471099070715873011325303627743509875803435948843096241517384832814585902507600743,1034939119167720474881880789463635995209968633920566728350760510653972418733022056953822686070,126335341695266617816132598985527985096496148002943111256409110364224999780722590464715639,1292740439939533193662187579079916553401614094450350660045706802956657851950443951783975083373110250719874273242094951743108409077351779682855827,19263333631313869586654539227224091374941324398298939629242208829565636548664796212774288312295153219176580638801947945039681122266622881,126335341695266617816132598985527985096496148002943111256409110364224999780722590464715682,1034939119167624096059000333703184117057478780004197757134113532345263086356794833002205129638,8478221264221176594915330733777367419552370771849463657184044156035598056612335307733242648570795,4842248049608755731013656731028922747408975075743188093937195297597189277864905116415964364190912901239688144143851989964,38182514126314935781598972455833617055808247393924248141127347961936826009706856358789036062790233873716104178670,7486548443654811912984328754821370373659361433160609500116288996400885260121567130398044646394746647293471738,59747030083524753148932281382153636945221300661957334489232961117118475263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9529265863729916223984659227941443339931857267249852864511644338035174525528871957352768051954394551209067776872318793309731012787683019730472593309018322643926310439056915176041196134365036987224935996104922697199750845332260141219355966052829670210016689127746216354211993700467442389820669856731481401042214302765039720479291462036202554282165936074948050951340621512820390385052587653751172869929608935857326867457497737634425302524394816110631336296251752008129802896755801124960012619230480778135633989752772813742328697895964457578821193146801505780550392007008378900757295389292329439471252572627128153429661059536197876035307281302521530679897819883564713830709087558784036902604808101968725839851713303638525781977201492524474839441881277873354925865753604135221364521802592800770819742941633438273971300220084621571501374479700378681486348742057374088857899566847215893809125325634090328920360010931379126445940533349005160838226675054046883038790090203799748070732325424339217760813291317595503850920827870677183069847200673116410382336505044506694001228124378232863279759282851285818297650234929190642085815217044733223067701306696507910282473748783634098634900002139179367415120261452515731849011641815791572759998486275845115301950052300142748072961819737631078664485520516804614529245274182133974648227503979629436950086806677067766163908913940141368046208084216837176815600088405046830209417196906877406647291240851448141182983768358283405091009753483791778025828628427208234882883358201450685169406447610979415047655738306293376271611296270422126392513571584602516124686892037892911760859074394828605481854458754571210024631796365386563283849980028254212455498928174567048164010813819579541104920246946831958336779783794113696560639416800505682042545779306102948086323911967391552691034559953133054864957312417103969757816079253658288401143084465073628611599986539507771786674262674332230471416488308240950302593058674693018042461792028971998378800069165526930946072168915856165319365474315934338597528794753594685725174544325553065754743128703352494230383141895857653283349648586202346872238589085907418267941692719490125845875681954161229855810368907542845473780136385896289494053990231968537105696042046721641369399063674784472666209836841250427218727589958308166320464601712544578321889265394493562307671992245870208008568786548801307782565931285053251312328777972770860131092613409112320368782213931959190362848775288008759598634158600617320886848905844508293774301260670775096304583678706263647726255081511211130458907138781982537280647533560745728324441461983433882489667725557251517768967316190332599232505514605212154266977090148400196646289846262485275623365495970041235752351497666162262740403979657251241970825850920615734551797456253536053571389528324932661241171046468591303859114090350)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15421794640535475254938011373626949142130983065188044926803205568034849012632948682134,1034939119167624133149758250889445253910496444440020704542012731526019665031154222157365620159,1034939119167624133149758250889445253910538350441977167223641725140173852533774162455311789507,150207039190337294883048802781220904472775614030936569653755289265721518078244037450640841,23079480892244889617282596917507654463369280844172759947551293747347176360448513114447445553275242496039043717123585464336082870716182015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18745748562517336207464167935665725611142106763703087677115898445671596797390470357910885374007849384170901044623679466055864690919103385828261884169079075141809337263608680799497225438416951373549366303869205231172449647385118055375969753078680205163753700800938638049863203490513408340739348284592119633714305939791144040843893364222416892731370252484886930561892388157735456245011798579931450792090791797886915866274704491395704467716427522983650086361723682792977896361935713980937449694237444723915143954399137395959798207298686539407839213401763019542638987606940580025817634336661870062585759735649554382946442182911188853275774891721591424741230280636950179146451027006000913983052604589453144738421400003630924128595269471582873863120622862125111355700031969746400935912468275783936016877088120987169036047369518753071820592269623230029154318655805694656207798580874312316804360966496407212744193902602058314747593715913066091391712449637893846761494165554269401421928791039322740741203651790298839231979690404942557443353001202562273946392159768322430784496267913891046115913295993218374953084216758019286282434297436566418461936849811391811244558020848747209741902443468746871772984221431760825210564296601460327550949906503113313383071775337258804011912409954094057573280567488119686350222089599141170479396343294331632546798312927959860099945861526108234187973100990024333655490875699325427478522863865455197666779033217614665593670634739086149056874089658321821951186298176415165928339363613178443414298273785144316079352782197498034993874544373052055595681471534192117824380477829371955658353964281656930457281841315455411683662822366676827143746019991614573644353406142727518612071309563743162631309738423970164740033745546031638515574330981894771416975770953311644972472136671291606771098646362999723587234955590068137779098978433556660753276758801247995566135118297325908942444617344830805265968519995890848112634830347718236843464748019718279519204205640703060870162602377592734067607356484937053798249681141774812711590998337349417653831602517124875350223817894593363822859963711113298071766376366442833303942450539732152964824817385937857974879996644133789406696978262929993900338500167607206647978110546979296097626748446307550621819595695038238978348376899762078881488111978698959312393636952534677539811006280740076325281029000117973019142052719423496750481472194004255089301543040395504156874967051867156342067333593798588173469521724171201019046079984468868752780881856330576898756791575288861392115475399307051414454116747003932733414704897891047745723230252470068565005730264897582875504345658773974711712629954897137589115479103981014157433716111957271736560488872588232028874939921613573459387097339475219786867673401920687402031914921114218224644394937)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1882543291080990631706300216507195940201536017368537180587442358297660471289950118]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 423 s15 11776 (Replay.Compact.unpack 423 11776 279438435033718122542159983309291646316157179344435222574348265879926321420144200997345681002276144439965403211635188225335368279150591574840545932058122982711594548739362860781608076457754559329467264184657518043944817503721533502926144390668412059122830810983115731524000133456397970650261820970700737609012544468107710335492091705477273230441134177015933709668038264748959064201755104202381518897746747588518101777467466460227157262447797923753853881508242140005600733901659374712959473672993954527735092163870165380482192140850252429991750191632298037809993447466511913666820491286214397347101970395679928570887589785372929871020566177110636435102103829534339972742364685823188152017687182766832889951276864779915846802682483013940134054492725346320982034399970452298951768869450733880518424976910856113732578354878055456793732048351715553931089383797484471499112562455920257160939370874539808696514890992109447570985900241031136909577325388740113863157881680440128019484279070776197231164808829714498859722051037863827555523808380602648432685730336592139338541582215547598292315815479731911119774795276834381514412692882447403517613496736455687455038509738437874653574270513855119824193975990931751175765621739797834694021971295882585265115751924371851413723591073255291023964730692857890787293267145425757649309488254296668124193902347486505213989972981507377218456826663712890721118704313629327235107295615635850378318214578863952974011697256093364957270748544329771935367372596016391939058480116909552169314909832530485357494207911954810508759513105693766154746761754346093615655401833051541372701621645251188869901754305961260508412165261416609562566173222747523734575127556357010748106537977070421468261596815406367830708329532626245772330733255990806282403839153391480319874324158837096655665327960833129601255924445590924357792231865667640778089368609163222137248361848852510523162737256960623575795183347326935214474972493654945671553200787968300198158233922633125639406521618741697168492047062852221033866100945173433309329781848359066786722971264714628635380367050741769518089239866672102141168202043911070355055090289458604690082239948265123478953519955708403678562723743731835827104230842833855521458849605422211764388982791007179811267471310417632249636241673548)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838162258019688470054736514050269513133021938887380148271738735307259912 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12198
  rw [show get s16 12198 = 33018838162258019688470054736514050269513133021938887380148271738735307259912 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838162258019688470054736514050269513133021938887380148271738735307259912)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838162258019688470054736514050269513133021938887380148271738735307259912 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838162258019688470054736514050269513133021938887380148271738735307259912 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b124 b125 b127
