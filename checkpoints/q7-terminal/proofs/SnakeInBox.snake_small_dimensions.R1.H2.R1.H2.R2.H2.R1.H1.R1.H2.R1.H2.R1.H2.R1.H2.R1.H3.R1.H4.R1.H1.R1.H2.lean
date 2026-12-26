import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 44531361898505) (leaf 79715733987337))) (.fork (.fork (leaf 44532435656717) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84114854322185) (leaf 35737953378329)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 34636831121435)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4292907))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4374829) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65425170161703) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 807196751205662003570263212038)) (.fork (leaf 807196750615330164414538596358) (.fork (leaf 4260167) (leaf 4342087)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 817101480593356629586108497930)) (.fork (leaf 4391243) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849414)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4292945) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 48933972254741)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 66528440164439) (.fork (leaf 4325719) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4227417) (leaf 4325721)) (.fork (leaf 4342105) (.fork (leaf 4391257) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 68725987057749)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 4366867)))) (.fork (.fork (leaf 124801482793059) (leaf 124801751244899)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4391269) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4391271) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 891386950410734484999266664520) (leaf 4358505)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528440295513) (leaf 70926621024345))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901611))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 69827243728959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841345) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 80823031193603)))) (.fork (.fork (leaf 107211310260227) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 101716168220809) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 4489615) (.fork (leaf 114908697059469) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 88520954929301)))) (.fork (.fork (leaf 101715094347801) (leaf 119309428006937)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 136903761797273)))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506572230797))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (.fork (leaf 105015642808487) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 131404458746027))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 100617462112307) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4473269) (leaf 100617327796375)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857)))) (.fork (.fork (leaf 136902151184537) (leaf 105016045559963)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 114912724066501) (.fork (leaf 118211393167559) (leaf 113812943986823)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 4587975)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 120410416455883) (leaf 129206509478091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 131406606491851)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491847)) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4506063) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 135804653068439) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 119311441764505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 122610245001371) (leaf 138003676356763)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490593) (leaf 141302345474209))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606435217507) (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 4473321)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 141303419363561) (leaf 132507192074449)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 136905641320629)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861)) (.fork (leaf 4473333) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 141303956300021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 99515533533201)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 137998977949721))) (.fork (.fork (leaf 99517546799151) (leaf 117110135758901)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 138551351017536) (leaf 13422362691)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 3088395) (leaf 3088523)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071563) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3514515) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3842195) (leaf 3940499))))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2482211) (leaf 2531491)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088547) (leaf 3121315)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3514531)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20738129974)) (.fork (leaf 21543436342) (leaf 25301532726))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 19932905536)) (.fork (leaf 22483042368) (.fork (leaf 30670323776) (leaf 30938759232)))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2793539) (leaf 3088451)) (.fork (leaf 3350595) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 11 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 29462429768) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 19933003852))))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22483140684) (leaf 25301712972)))) (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26107019340) (.fork (leaf 26912325708) (leaf 27449196620)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 1 1 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 30670422092) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 26912342094) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 25301778516)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 29328310356) (leaf 29462528084)))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 34160148564) (leaf 19933085782)) (.fork (leaf 20738392150) (.fork (leaf 21543698518) (leaf 26912407638)))) (.fork (.fork (leaf 27449278550) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 18322751608) (leaf 19933364344)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 25 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 25570508920))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 29328605304) (leaf 29462823032))))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 31476088952) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 41 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22483533948) (.fork (leaf 25302106236) (leaf 25704759420)))) (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 27449589884) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 44531361898505) (leaf 79715733987337))) (.fork (.fork (leaf 44532435656717) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 79720028971017) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4342037) (leaf 688339998553290462583100424198)))) (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84114854322185) (leaf 35737953378329)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 34636831121435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4358439) (leaf 31338833174537)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (leaf 4292907))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4374829) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65425170161703) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 807196751205662003570263212038)) (.fork (leaf 807196750615330164414538596358) (.fork (leaf 4260167) (leaf 4342087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 817101480593356629586108497930)) (.fork (leaf 4391243) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849414)) (.fork (leaf 831958574674898568059919368264) (.fork (leaf 4292945) (leaf 4309329))))) (.fork (.fork (.fork (leaf 4342097) (leaf 48933972254741)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 66528440164439) (.fork (leaf 4325719) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 4227417) (leaf 4325721)) (.fork (leaf 4342105) (.fork (leaf 4391257) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 68725987057749)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 4366867)))) (.fork (.fork (leaf 124801482793059) (leaf 124801751244899)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4391269) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4391271) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 891386950410734484999266664520) (leaf 4358505)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429613)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 69827109511283) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 70927023808631)) (.fork (leaf 66528440295513) (leaf 70926621024345))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901611))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4391295)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841345) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 80823031193603)))) (.fork (.fork (leaf 107211310260227) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 101716168220809) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999))) (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 4489615) (.fork (leaf 114908697059469) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 88520954929301)))) (.fork (.fork (leaf 101715094347801) (leaf 119309428006937)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 106115288539289) (.fork (leaf 123709622067353) (leaf 136903761797273)))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 121506572230797))) (.fork (.fork (leaf 105014166282395) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785)))) (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (.fork (leaf 105015642808487) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 131404458746027))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 100617462112307) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)))) (.fork (.fork (leaf 4473269) (leaf 100617327796375)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (.fork (leaf 136905775063223) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857)))) (.fork (.fork (leaf 136902151184537) (leaf 105016045559963)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 114912724066501) (.fork (leaf 118211393167559) (leaf 113812943986823)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 4587975)))) (.fork (.fork (leaf 128106595147973) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 120410416455883) (leaf 129206509478091))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 131406606491851)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491847)) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 132507191877839)) (.fork (leaf 4506063) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 4587987) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 135804653068439) (leaf 1163737994057491022556762914902)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 122610245001371) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4587999)) (.fork (leaf 141302345490593) (leaf 141302345474209))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606435217507) (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 141303419363561) (leaf 132507192074449))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 133605898215603) (.fork (leaf 139104933028083) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861)) (.fork (leaf 4473333) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 135805995245751)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 141303956300021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 99515533533201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 137998977949721))) (.fork (.fork (leaf 99517546799151) (leaf 117110135758901)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (.fork (leaf 138551351017536) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 136353133035596) (leaf 138552156323916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 3088395) (leaf 3088523)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))))) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071563) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3121299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3514515) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3842195) (leaf 3940499))))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2482211) (leaf 2531491)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3088419)))))) (.fork (.fork (.fork (.fork (leaf 3088547) (leaf 3121315)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3514531)))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 30133305390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 34159837230))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))))) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20738129974)) (.fork (leaf 21543436342) (leaf 25301532726))) (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 19932905536)) (.fork (leaf 22483042368) (.fork (leaf 30670323776) (leaf 30938759232)))) (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2433091) (leaf 2433219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482243) (leaf 2629699)) (.fork (leaf 2629827) (leaf 2744387))) (.fork (.fork (leaf 2793539) (leaf 3088451)) (.fork (leaf 3350595) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 29462429768) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 19933003852))))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22483140684) (leaf 25301712972)))) (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26107019340) (.fork (leaf 26912325708) (leaf 27449196620)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (leaf 30133551180))) (.fork (.fork (leaf 30670422092) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 26912342094) (.fork (leaf 30938873934) (leaf 32281051214)))) (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 25301778516)))))) (.fork (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 29328310356) (leaf 29462528084)))) (.fork (.fork (leaf 30133616724) (leaf 30670487636)) (.fork (leaf 30938923092) (.fork (leaf 32281100372) (leaf 33354842196))))) (.fork (.fork (.fork (leaf 34160148564) (leaf 19933085782)) (.fork (leaf 20738392150) (.fork (leaf 21543698518) (leaf 26912407638)))) (.fork (.fork (leaf 27449278550) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 18322751608) (leaf 19933364344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 25570508920))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 29328605304) (leaf 29462823032))))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 31476088952) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20336050300)))))) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22483533948) (.fork (leaf 25302106236) (leaf 25704759420)))) (.fork (.fork (leaf 26107412604) (leaf 26912718972)) (.fork (leaf 27449589884) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,1862084285640941804983915515909,249914984625692740376979467474434691078,2436488464164506157716462047242,149555675439302476629079998582422769682,36348583872420101510567642270797845,249914984625695158228834904699001540631,15659842670925289361162544214577177,337644682622688423273183280481670402074,337644439144631823594504201035474407452,170161711646017024453073155569078505502,36348583872420101510567642270568479,200727545178449032575217684647669960738,20771574467875787060727238515757091,19554312888324648241630495588716590,19554312888324648241630495320215601,305741587804228498985678562294759821362,204715715923834479875035254791665913909,2228539930171862519384753442877,38944762041267400733681391961641028,252573765135816230549585931142220648517,42512821916204311943080085215842374,180786690887057399296261342489443831880,252573765106100831984798803976665862219,65041907921175605201674990179909239969990794612815,4536095224758256227553485590608,36348583891762914624401709066096723,329669314529127012267222960764056244309,40161567950068951842328705229721688,334986226631124635566015799560618381401,249914984625695158228618696732784169050,2177945403340812686520137377560824216293467,1644360053834124851059899494347431228936284,204715716399240931661029344854877540455,43567269502090665129625028923592809,170161387127468201730075197489563570282,1366739490099697801733747252476442647859316,170160738001191724314198163192827875446,17525824332698954829484502415052921,196739373710084838569004015051107209338,4753999269073820604872522731643,143572283387420077274761663656783253631,3169205089899514502266808701056,139864739969,271180767299607057586199107654264819843,334986226631124635566015735788138664068,140940972166,145237708935,110339657865,297766625527204496884829708158133866634,337644439194149424428049649083057311885,41216362200273177183272971102195856,252573765135816230549585931148931764369,337644682622678749505226878858565652627,271179793743935201530920368754601496724,147387617431,129130860697,42269670743487100654289191162679451,2951377208353343733151826251932,129667010718,146314006687,139865002144,136650199202,212692057483959033993285391561339703459,310729505017195720301613220,140938743973,129667797159,334985983202574757716887362800646361256,24990355211791360266338923818127529,329669314647975301553575518833496035499,30506011848043778176203174583111853,304677643984648196863725743,28337441763843861024945,249914984615784381850534671952799076532,35537218121318102752085457021636797,212692057929625910616795628322530791615,329668097554835392535778668967513034944,6154882267793533346930356730734165266135311712500276596931,35537218114064400260445069748408517,25680516146477993529542,162180745131974368052331511499049046219,149555675439298849851621154694898651340,39674790119581311752153971198857422,212692057483959033993285395959386706127,168166896007538530054252413313636372688,42838212047354374015095657042874577,20202993461656632660168403024515295,170160738040838446568459869802175402208,25962752021863400093072131648688354,160191122384636960750403366699757211877,25962752021863400093065534578921702,25962752094399687139706233443356903,2416750340277336151345822830824,19229546761166655046053559698624746,36600988642528737661163,168166896007509513620918272988767719662,35537218124943994551041024373494001,196739374185455023761037313553412002035,24016036828635119678110564402598133,265862232723678546680097515606527971574,265862232723678548598829126245079847159,33208048793643770974456,20528264717921630841987060077302017,18255703873922563385206890509406503,88065509948320893520528196599212738684890528387432,165503815042186733374693632004379283819,30831758551861236223853474155991404,18256307991079586290118074320982381,165508114913033589042080036710906237305,396611797689317092366376632751418916847451385821185211284997804451,149550726135173639252497737314853360038,209004190203027195483829063202642501465242642108880671530757198247,51427927413587526823638209633257415090717099941014954784887253,227088439367347638591402890192092835031749009172541267627206600070799170998743,231611899137004948422197928662276095729489085601773516338552559747271019991548,30831758462400725410223732161384957,720782625097391068090536075675768332104607499200936729264296202751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 48789616281410182804551838350992041003814586933356619582701862370783199449300108129820363244750690447744991990236998541365398573770068838261261546053240819617596389984934732931824283207129081344652678718209489295053941887074262775097538157088498874275336022802539495921717793031801891114201213256842375360468364051842721835006400452903226911925463600170171459376139647868904615605443007771210938901252171611909830986007008346353160523454593422904361697494370193368498815516843109834445419308777352770411546045846347970855324385285081932712499463337462018184778538924461948255805516942714390103131492060253422582310558150949757004803506181023113226530001023382189749140482526752747250734362164256228520115909484394311906380748540638879257858388911187915678525712285006335209194311863889084051262021524480438157563891552985923378523265482685336627244149549838298917775174382500353473343983964795721218609547947026500334934582655845782151070436412478335253713720733199083875876445177506064296045679952731596006202814418694478759929009598840216289720583334667277409475962681052109211879587420041416673531007995444203391709693127476179164486036974250638035267168576837292628002374346720714292996333510018091308871181422228325966478226000990960117573932494763391261680683163402753663291538358691296171140624097082688377986380353807184672245333670853102753938084988972810329201507380486001362147321727453070372634829347514757100190882927864087094398369759906153227963671232831408309338548800332331917941459602125591536352678494164275316747359879123382383822210157562775953036637107705563892028778735151737713441661556174639578161687687076871524560841016135516173253998116306289265881270768140608945702826867812565718395651388670947123090977831652406395385103661289473333755546029900977379389282540666528878969889096570026531173720229526514524079372417314549563122051655012576945815207845424077640020169972621473975728231137098732964459374848905256917873623565209078484126418812945061641306573738909445068027076282532955396068459489418808441104280512303351144886226668439645997628861483553557988047395856334082327073959669400412683224904064321320639014447117937861835296167495471683244167385538783486486598508793697406628429081708843123378132510477965221004921398301890231196501333614615019545560361231651092176242502483093011694060094159364203747631025840619910226743572464129990479113619096193366348361972307253006178178938440047984745051320145607285934290823674355495266094289599073128688227701873611872276892039614237664359200537751769031230872434139601152977225432413081252720979739562756513376875690110456982941236202553484375702566075999227976384253004662870619914008709267913490059385639297159619319865570057544943498379099343354080084972354568484952216409866444586330135106677464550105217608624206600611680558727781211987892493443520657583676719388167338689771417083867728484118074107080898710739253689651438856341661022489497875944338535115511281513801592214804227492923598488598799160311731130914409318323648073431712120970068964423041546868518623249275787896265234211994375026885727895204719447982134757778488092747941836978228150112944366496262134217916479611063956861263284374860509996988013650705653498902492318400627507628026706184496647053691463061071618954928693533490683609658344742822)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27720662372557575055958644900280022949116270532010803670409107825108455975,43162096766047774152942870219264552,15361086231321041907464925949784976352170339128378514925532392692961009210808372138620,149553078914501959391366305154811564674,149553809081247690851339437669272523400,24989711368122979023220606944547499,2436499344496882689379034403614,2387001082933180785044805161904,751328401830199965595201289394025873053751355124290481,43242750948432238402841872903017402,1860302161149883636600121090237185622009122734606367209471154465040409645543429051,15239595304139846751028191971223024615498733441895360179948083296353903647496299713482,124842764835310379065108240289642872564985154253419812099696630841396157302569357457593317,1225122871731650632341530827924747842786283,15239595304139846818431350853810130541038360641296852942556026013779590465905051669501,1484698602604108366777168194966046729751206214989288447]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 708445487280178287731998818008711641366913117056523528926176857728645165983927944142337113232752108133579894879889540575818457281986897770318856157155123438687633190236483427367814918116604283266043436224174704318326518052993764327442129744439530620033477781024239707895808914355481733191719015483715231089041154031925598220356163065917890865880363012558352357013790382435690197551313579922242230709882424765322274033605040788925532997026178651590742838476971444107198464236221157087898652794102306793392249535266125458260569990920897361116689391875474948381982307536926244041917873772732375970504585601238405511529352071431534727530960494925508936264365868717074836291454451503306676512396662924299257641504353775631783633060887258346447410157187522236601850231189154054755695639843959637571917440442246018420398937902784543193883158914925197614153797958518823092431541784742855786666369611896123697596922360351736229345350200136606003265396778365117807834865748595220860209142288900109554674507889082194483094044087937969835188279778448270494812057534170118435462516309107273188455045925661589385373027145857820178676188637022210503041672283407977599571241920129114091562513817865174018281202175887288849614814628821589108061902209489125467755570547119843646013682539854779962278662796690985377542889310832551241324134415365429017325963882345695646839198771019398120247093461956979453919338895868896875689347242765092983835836913194084777105302130847140714703885218125672776622144778325606284041698066380571972634767367937300807515083421323754122243007770010259648607828496596929955356509671114311726857356408337988475901981468642313787287005342413764460105436051942025371577724138868160684293962351762171358913575588132086270739860982902681517265499299944027313311913182613982855998056393925550009994946878416852615891160564926670373397479963365743579177580371999536016169207308261144449782298882760502826443695623439748663780540080610913888439381474240477304738892235633099999834953020963300939251065988248800440106711938973039987844976751624436435399917436107937716075568446257892676500134346602468300412005681496560747804849129896023813148367237545799970002635814528407433877148007875053868775233950827036837207844304205465326989053556877141396122960510327490989424557992068936954742993483520738478093661703378604541228600236071870192121224626764865638205333934319030088678168321208093149840380973849472246302454497692942324819358255387528686719187922650612968390366926206752765912041004120323201036052715439150737171449692057129720028862588817943594857537813275163425387383882092479169959727521349766516477854985426285626412198578977512009927499117951579202786879715910149365483402702937209992595390258181772644376881720854397784312962403473863697570933298640973596177604152)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271179793743935201531046476141237638510,252567355894381476621443718037472712049,41216362200273177273388948142855540,110464539657662851128889948975014919282897734615850564938594259534419982785900145967132490411618178421,111011352338858604109997897728468122390262464752637259146084518816853924227559975946836779821338563958,13684689660797132577174535551193173179534240352505306605108676092294163911549592696006195372201335,12883694522326791296254689958936069573693019665758037592774797654110427856703630964464490161214840,127415732778812228142268729583361844994188557842742303446888941747667190414831632551323691687425971577,127415732778812228142268729583140989111091259801544391259296076933188754927722180181558490912264394106,3723878398533908730527130326397,4753999269073712500876392764798,297767842154862020708585894520412968324,309095864752880692239943469885222959468078439345739830452440311680696916668579817412144033461582857543534282329396614,265862232723678548598829143839681811849,32454242362093741088905258800256396,2911758290802637286683556648333,25962752089563983969351706162402704,271180767438245461506337321580575331730,4605887305034409347771755902248941396337196068606188548652731357512176417709244945858928060243693926963320213,40242836246231324739646833957541270,148459853207,4437082994599965164110731023768,36348465030176330186136438178846106,2221506200552036980309000792616955120719259,4605885061461677979514573187678943127357701200015656021425471259484467722816042581827483217027297115912639901,305741587853746100557093773290724791710,2341300881777161219535163002771723456517535,38944762046103104066176506045404577,337644439194159096572332202881644893602,311059148824479106845913790120268010915,25962752089563983807211123655054757,7405832655303098032860190200639126858159774909499028280743,4952060006904763897976056321448,41657524977320113908159717963498964063937754142124,42594189297145527381072347183257006,35374632025900666463176820036081072,487103097633259052834498305780437666576614059545738941324945626553,24015016763624158979734246875469244,212692057483966287548203083734434747838,329669314529129430118844100839923422656,329669314529127012267078770800868201921,44542568424457712653901311507502531,200727545010123037155373195676716570052,38944613459447729001544549563110855,1644360053834124851059899494347431228151240,212692057454248473050364196373801211338,2528848750558450094743018304360941732353768238605174033757174612594696784436581549186389818543793606639959368835113092234855684609492,41945152189828673927506035142104533,17841908446492996245775707139115049466559206872,311559842919046692059765990954666155247404366079611463493259498954706887470498988641626999784314048965191549715584473,204715715923870748239973569215937517020,30830530399281991810323858977592799,30830976061325863755319075577107938,30830976061325863755319076650915301,2693952182760441666778899551720,3268289863133308068728265840105,329668097554835392831448998308226799083,200727545010068633427437175704557557230,18323786504437859162354510866836647615571782746135137616233669249032643720801199865304221726381552,30830530399284353119650679734310386,305741587804222453912633502745214981620,24503042583960572545713160042518005,35537218114064400044272287634626038,24502874109260193320881697697502712,24502874146735860711267074377717241,5031294213457524220588436395514,22392612138036380899976930207602171,30506011845625926320801133582652925,196739374353872897248060642359234532863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 370842504879522207562124405098045499151897360238653843566572094277791054645652620858870700479803616969603028898557917479216283614925067192201524238997183119948626074458540544388474304246127741236089177741464232409986434712702576501129251733457219084682525140675060604019633101699697305429149419546158265086250547868949330017767222783904341537462199147667306552396564167867544850677378554904120050194518398036998567640674406099861850792796063665692938496106634301564256708365398527229909329864046141788129416221613594905444459211124354062241406273231239826124152059086738172275565828696842085973065218575764623378097290482390106401010742733543974397226600825956094391261861330706830288373818771037970317560787450709141884596518488324390544243129271726783303423167852265646861728457684182479716234432689147916673901589815611663945332404260264453437456268919510461126186842443521358877411538896819518337222322252958107762176737941810002189193035813698372708989902345019464063181904488554468608624298112112386540566347656439555647325107366556889857412057029499314027395091870172244288637475141760234022870093040423334791196355719790309805016273346131134626728802045103289720036741359929357944641721611964692017513025000602815857937186544427313662841504412836771283029902080169932105295006187522905152050998811589873867356226806009831340462449041530837030308738609863837016280468937930258955302215871165071842487224106824494603163787655795410874831795501237681405401185492497330681516806304897189055547310115546008386101248236003023378885193805088742365222051218283759997974908758954891835726431377849605056026330227616908309092450918214724098736589007078023759068602666732704803258073418704765460819146644611142410751423081433822056034860019541729294206378502204167321985084506559868045414155556413092987349019217010726920221949941274428282385942075099855546117394156155274436961631735802043439234378395210366616749079106430773291745670864826589459847298021510962975078333352588611768398902206204233368522456113908484928437457366216378982579534769114942409242563687622577566400290770770918202873360103807731973808916730614668031654955926156658571725796710896278194377872405329152270327175138762450091182378407192814198637611401148738512830964103690848316993844127820799863400351500940733550271262047101785877529461360850126076650943736262188323558931977126890015197227230423477247431002353428773252158728198223945314444040364326720397692365123860263014342856696726151655165199067945426750239481157698543598362625172377298851284409810599362410762616151233680495209831529813328720649590930031580048942188402681443674572341773504747374124179462625638978528923526034452876141969808248886249236557561758038449103915843098730652919453177325244537646250835688921974155423581449542517780371110248882135039683251272908460097476310991141087448470207144838296323859432162558830088431426864119207729266714625350221163464667710072432276950202908944642861371630175543854191552110513893075774169603477988011975398743032366209022294423528018558312649649304832008833667479981665950622623534073339548995492620199266659336556)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24015571422417713554258430401975808,30506011848043777960030392468936198,380176407275923842260080016913644009504578146004178439,25962752089563983933327306921514505,30506011845625926320801136804271626,18190287314692802282226534462644572171274320204351371041715716983794158645618131356210881024333324,30506011848043778158188776342066703,25962752096817538833002882751960596,42837340469862738669863241236420122,43486615319706200879726026239841821,18290411707001594942338801105121269926646321978836839140306984559160825195264098881993207372158498,18423910896746651822488489961756866933808991011484129938428674659649713928125388916369642502592035,45110475893359959425771834543511077,45434994447018386152554990564087334,138791065127,138791196200,138790802985,138793686570,41944676733798531495709248820713003,41944914447302065171209562179835436,139867362861,42269195287456958222492404841289263,145239021104,145236923954,145237972531,145238627892,145239283253,145239807542,145240069687,18056788124947745402055133153565453601246444680840556019990289048054866255078619796551351465514552,18056788124947745402076845606008975164111651171704080243594026883305269912756841321834445893899833,146312435258,18190287314692802282204822010201050608409113713487846818111979148543754987939909830927786595948091,140938352189,42593713841115384949275560861865534,142011307583,142012094016,142013404737,143087146563,143085049412,143084983878,143085180487,143086818888,143087277641,143087408714,43242988661935772078342186262140491,144159970892,144159577677,144160364111,147384473168,147385390673,147386439250,147386046035,147387487828,147384342103,147386373720,147387094617,148457952858,148461098587,148459787868,148459984477,148459918942,18457285694182916042504199723472244622734451778782428414355359349521532453662489899680656856815199,149531694688,149534316129,149533660770,150607009379,150605436516,18724284073673029802803577436743438637059789844077010010598739550499309919385069968433527117682277,18724284073673029802825289889186960199924996334940534234202477385749713577063291493716621546067558,42269848960903835281478738002482791,42594367514562262008261894023059048,43243404621879115461828206064211561,42269611266746657269405941041075818,43567685481380364176538565123380843,43487744333112172858460556668049004,43487764142570948211683791339722349,44542112777886345611356556604085870,167498630502384936122017563281205630575,135597158603546955172326193821592458864,43893095480028267547037878207059569,44542132587345121000604190248212082,37192095212952838641268,25963197756440607443559670334101109,13484440876179547256944573849489125889025602370098945915355744572072751804919451412003477296092790,13551190471052075697021227750057143846467586029374665423106020363385488797309567376322848025056887,37159692081219635016118158491752056,15553678317726102068148038279218975214798504208897910845502257285043489940409923659099732057364089,15553678317726102068148038279192015268131353569103243830415237654369852795987383086618628447114874,2931508511770125558515583161980,2931520601028285667213412931197,3169281252668908119266956416638,3169281252668872081673844430463,4437086614293784211702045218433,4437010451524426632295009490562,4437086614293820249297304688259,3723878398533908730527935633028,3723878398533872701730916669061,3723878398533908756916214699654,3723869935610413541557664487047,3763492480381300689683561191048,4417277155518394959670354581130,2674044787859293618926168249995,4753961791930654664802058638988,4753999269073784576075503769229,3327718239459457803828834080398,3941850147122770305940413683343,3307908780684068547398021355152,3406927058127680724413459469969,216680227961899869652869847697550579346,4991683760158784831759117457044,4991683760158820860556136421013,3723878398533908756920509666966,2931567749578026538715247285911,2931509719957967308410813945496,2753243933792595895187973281433,41216362200272439403626001102968474,5031297842006212819711761979035,4991683760158820886944415487646,4991683760158820886948711503519,3565412400770423373424914339488,4753999269073820613670764811937,4575714142308998702819847902882,4753999269073820613668615755428,4892646137688395506226247964325,4971874301383395579727426819750,4734189810298395324043813131943,4833217761362263787724288038568,4437086614293820240499064182441,4437086614293820249297305212586,4437086614293820249295157204651,3169281252668908119269104424620,3307908780684086572791647114925,3307908780684086572792722691758,2931567749578026538715785074352,2931567748397308810611199841970,24014927634359034497631122274653877,25962722379003041012127721604519607,37321971173552990736608852999280312,41216391921713714539212265485670073,24015403004544226530929624579446458,4753981135186490356633856153275,30506011848043778176238358955202236,40891843652658051479112226904381117,40891873368057206489992155247580863,25962752096817538851015082238056129,59459674890208201036099136939375703364598566099826459122177730,30506011848043777960030395153749702,30506011848044368562144912617510603,35374939035030261663501614721930957,3114405128405215571334709015980356638424259097627136956111,3211666669366701461346791100682493295813826257,354244615838900883189965544579389298388,30506011848043778176203183173146325,30506011845625926320801142173079255,285803330275256584802972368094839117531,2874789851868243486443135362184751184418525,1481023850745019859579198114395175669470942,36347989610424589072672802137446111,37731410423494066008183387035821404572286049406301331790031297412800157084782462457603217426139788149951844947683,7239232804119049745371730425634590856876680098575943128531986326591212,265862395022569459364706811967606888175,305740289611161948329642283204863235826,305740289611161949215212099532488087284,38944762012251852933385782236813045,212690516020761455292052988652118087417,353584951541336113086410922290035365627,4753999269073712500876392699644,1341079759840499971006083916684386130050996685400184573,18290419860119582576849081159183012053865722494591346190196833328656204465046632265728456482985726,25962752094399687247816819930994431,25962752094399687247816819124770560,25962752094407951443202838046873345,3961659608259324773984574412546,150108459044354942258060046875458577139644612384278039897101351160142954917403076388724847248209450755,18290419860119704097406370781969309082619798188235795586578270020792627350810563164501685259310853,30506011840787713978897221459547910,36348613544293942338457013966608136,311559842900683024918650174232304228831708241538303931022227714837916302593021707357557205358723697453727382266550027,253903155390880393487528392235268413196,38944762046103104012139907586725645,5124463661671664975269473906194678572927309114614624921354938084550312393106587167584012753099755260054712107810714392337,2880193821469335973430541766318724724397842,212686865177201814554580206593533056787,1742330799531637332532295116406770067085076,25962752094399687139712835882325781,3763633938869511260075741550359,40891873363221060489695665292318488,25962752021863695313050305719441177,38944762046106646003185838929745690,5665069926916418109239340080740348069509666590,24015403015424558907461287151802143,265862475865002155865607695309296113440,36997412994932236559161740448995105,24015403003335005581424214561462051,204715715923870747649659740058528388903,36997412994932088985341109347817258,24989711445502495691966087917868843,41216391921715633288841700593538861,37159860451945310204367207345002287,18423910896746651822491205937154520292777195824431768684973579702773949249057625446173013906134833,4605885062281963779431526535530471874806847099188013101453067113023073155572075127232464985837064132740880179,38944732330706457938591391767598900,303084186616800300898129499820508059445,41964343434077515671583358318487119015909215471751606002810431728223852342,25962752021863400093087530986477367,4991680133381362016668612302649,305742966938750860027394045231904462651,3114405128404368115794575498863585692045426701708126656317,180786690887019922300633359198328100671,24014927634359181999515117696554817,5031294214637899650934769096515,40891873368057206490011954241607492,4575714142308980684023291909958,4991683760158820886940388955976,305741587804222453913786439643521488713,341258444614200906683808091031364788934652587824748363,2931567749430452586125570873165,36348613616830967308897256181634897,36348613616830967416983647238526803,24015571422418008684149211246237524,30506011845625926573037906215737174,36348613544294680244259755021211479,41216391921714895419063365491627864,1229688496491355686978392206319428768509535354037820425702572750720940798331336423663799829200490159249241,37731428802841881376942149283895737189034369576722009456501472390550920429816065964604746140144523734151858329435,41216391921714895220887385137387357,25962752021863252519134941309998943,212690516020836418285482280756957943648,36348613544294532688325962169227106,329669314529129426429441249515931178852,2931567749430542671314674816870,40242836246231619401088478442166121,2931567750906282192812317611882,24015403015424558925480083706877804,1742442458415276322546730454003616658528113,329669314529122175530854708355058374515,30506011845625926320798943149823861,38944762012251852897356984680978294,25962128096456232452716146101065592,200727545178486508242608070025156171643,2814900155290158374912647394560452309620604,25962742118343085792008941171906431,1484762178059136712309389044516303180361157172960597891,40891873363220617479517355325953925,253903155380974455616898176337311635334,30830520495764334128664042811561863,253903156569399311477740446670720538504,329669314647975300667699457731209992073,329669071219445975590522201567422584714,11330096293040006539402480719477573655202961291,3114393154319847559569623827010099400595163079416817489805,3723877189607836898926196955022,26449272401930183902095358774318991,999833005276894003836501435680462621277332164766177168,1595459959802725429652189596414422045134519129371416466,789918928026243344129705681631142200351380903371430574218779465624,4437086614293658086717048526749,265862476172014912385984982352971143071,19148842992262549350840910433327009,2814859607507293618933214021940750292457378,1030085803425866628615685380005,562241829025340471414187230309080311453197026312843153981771719155557959381509553810319565866132383569830,18056788124947745402055133153565453601246616332315581289603845517494247845359870946129005336696744,19148843016445345784024781799430059,86177519532,41297402677987046171928926058321838,34888101785837554388561591849424815,343615741612568149783125404800753407921,289791500535351403996074101564446775219,149835052703757065767639463177386437674757492761101596033091242496159626320910286117442474248608257973,180791640716103037802978328794078910391,247184888090969915992149050987951806433587981266647591508086476302529568473788321663915962,1742442458415038590909604812374814252603324,337644682622696886934710375181049501629,25962128096455789640779783964759999,303083537579696609788990885333387450304,329669314647975300667573350337057658817,18724284073673029802809912135758668113729781049679609695675820007461013440943198020003203941242819,36348583901434321181318742463748037,30506001942105612253966901412796358,25962752096817538851017280993007560,212686865177196978851373818865549481929,200727545634048443732645679314963470283,36348613544293647100473241506715596,303083537579696611560004540344373090253,25962752096817538850997489246410703,329668097554835392536229035534836045777,30506011840789780536655439535544274,30506011845625926573000522282571731,308697357245904552580934835927526488632778734812605860250092449932980433708945752125359350996347537774409131597885455203395803093,3169205089899388377286107469783,24014917728420868575359661779752920,25962752021863695313034909334673369,354244615769565360657607717522465986523,904041075565377901303083763644125965554756691874289630,291120891374731728695160988175095666655,3723877189608053087101741963233,24016086405474498940258565040117731,372203474579310141894088338353777874917,24015403015424706445376282910922726,4605885061461677955070141107414692799591282775341566359215704439493832722451553057911684321007210715653707752,4437078158896686718790319642605,271180037271499730046202059479529035758,41965017434389698994899431035885241410077246356048445281603365106438445041,2700651024622568841397317967286723029669874,24016086481643909323871688017057779,36348613616830967308897254302586868,38032207387578941901826903192708270904222730069676149700619901571744863635986832333234564034098122565221720627189,25962752021862366931282223063635959,212690516020836410021160769758677702648,1377018814961397298710094143134070100016189727008233465,11280538132163766671033091220603819863560642821651993860091,265862475865004573717246933364547753980,18423910896746651822488490734927722111261310458594623358272617601523361617569558190511724785932286,24015403061363887770891570612672511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 431058653827606540446896020243093821623080586122806549173830479751395410006498023586476258131727493430189985711609603724013351685183667879777496944706987424313648279826647054700137662579547750381086384783587337426299953975913791600632009740368825868976265323940945282679364055552393281057873584129810004786824803838754904006265001892999532057125547795534594348508373622688663080707681125665651595757657307390149224282932563064121165262783071297830216373428284880483106032223784373622297643125872190419108993881966433892837310052845676809863380892584604351832274756559690341160246175773113740381533419336985857467564893103206268201785354638876856350717242724525110751829545797399948724451017104534560904404402887558648451181588233201633743015596221515726031965686078058651155957671065988851453904127311681170006165565048695953371569858634967120999628682950449247863102550387122140443547710794207794762752075119517575806580836418572622694296785541332050791516988304851928477180427645933841979328466482909629831209057648733982544420416195085002132041075275409313934375840820246907470574133966689545462767112222534882915927469828515144975341733590953986562707466937918517660618996431798881832570588082179341800597011403212662396263526170344840350827409814813106984453118267375936831745790932469716771957981947258564032373377037383610879447130596051224685000329147376934274923078627912296567569581334758806166935446544316504300596250996532090542126311867813210693783860284633781104024737511529127240298782333151506554161750667812931836120634866812444989602060372972747586893698572823535444693952654930016854171845611589125570292136848227229046440035526314584206870142056517915476912033836375343814816455834131953345891539611339594337553407248438142643006988321962426216039384108697728712074163348198337311666302054903956015161362941481190628169227178848700813603850993588364874967071957589434625744658828024378308399304664880474715228951225947210744125456789756261226354116559341770078861623311061275304879137225717986885888762551534687530172577510033458006335055304029133145544264640061478391588368450810814889790138272494876320119032206959202112181937946608408470517897983284975474001415202585829566975650098351378312900413730578396887302981726036002442555963052435770416092223999335106742005876070477555598401014850857202057998194299677071719009738293332888827255417940561328459285115699526812288961517116971798571266310295082928793763703797902788833696747153595889519035678735880835401853610105436104830389071617587672134798398989473295859025650244706871100575151423064567679801273254458221250411994438945493180832762393702767499716699067966462357037537585697544624558040626200093355625140858369143757541556809755597473723203687071977714489044784471590518424477294333376448516258062480247553365973518142096674642528359037215112065407673751249861432467684054220860091018168121621180075190555779171470122518428520223921989048228330571188125449277650474480512842666385524394745244357224305930241385178476299969116131505949660488549175703363726856057247209884061113676586209688886570566779245734771509677154141525416223344887421011528014173859612906174094774273734898866668861095792671397175027128178523366239502781448165457921563981779391282023259818863506263729956453839689114503872702964850782610528458693810099764041381737235069485169535476259733718172478747635351751292762352930478797219465184990686204700672373692062443762571438987032094739167689677978692351859570954017413045407414781794126155609371818329335537274457394916694899267783767994366689656268082076010558023704130329913408641230050422969374360549654409710910581463282656728653475506831710870577911332011897753826656925849983561059517796069744346512506722071773472325428417828637747908245373610643505752812066372244858486838557904220810290829834564099184449758746029105053048080411566505779778777799194817656376864028532917170821707907098058779808923294442812963108483541940575282318658558419473412893620090269398410815442568047476940632334413730299779208175241723561888224448711232212918083221643242491498463254498474143425104978904334899503291197227749564003956043500456937221215112385574958891471999500261684984524455714484922549289512515135482060921026831628652419213955444735805876391528660587700886496523493050932)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24015571421209230582608956893566976,30506011848043778176200975827376129,329668746621658105445370254809787537411,353584951580955029456525739244800514053,22068856289649154070303106226591753,25962742186043669632272908510730251,24015016763624011405781651561879565,252563705030939839788697532302248220686,25962752089563983933305310782461971,25963197680277837977869680838187029,305741506674584039602324779197553580055,1898642372769299568865727329002931551285565621228423319142485065230687667239478703744973117464,200732819070525075807874669437497317401,350936555684355638941192705867319154715,24989711416483701102559725712349213,22554663466326436531393935880427550,116933601584033244068051948837183066426693714745378,4991680133381109777697224824869,3169280052597579692217973643304,24015403004542750683297541253535786,41216391921714895004714603023603755,25962742190879372856668437665585196,24014927634358739277657348667316270,24014927634359919941346655232825391,180789044280397931634582743388680099889,24502874167286566609022247913330739,25962752096817538760938691644266550,3723877190198438993646545803319,149835052703757065767639464987521363379998907021749064212271610039939573218559598875317951887338215481,11280538133259982205459231384879482356524236259778277808186,212690516010925636152086164764332398651,24016086481648780129022466124453948,351586159847331051444157930458828609598,13551190474036865047951638198440063234035420314972931649339837096866118801699262667401671492081728,4642603440866570056375354393641124637277259173611153698773005699598491488965190929965142479559823793328330817,212686864563100137711684613937781184578,303083537579696610674488624275496638532,359053624936848659371366471,455767690506018993347860554,40242836246227044608562604036069451,25962752021862366931282220647487565,24014917728420573355390289171454032,196739779833645886687998519554443843670,2931567749135250637747737106523,271180037271499730046202059476307810401,271180037271510610378578591138880165986,15987550683899363759756668328157221553090281165671072872707830325727494553406845788999701372180617,816250613611354318488446597952844399556456466489254114783501228171,329669314608361220001169399044191557773,22068687851210498055109441380161678,3723877190198438969444136556687,30506001937269170889537466087020688,181245383063859461870531700954049100557894309812369,40891873363218994166107038874835090,6794696479047044882610943478612463083352988806618000326265632303552663,38944762012252443193167342312888480,36348465030176330186136438178617505,40242836246231619959596413208762615,23853846944154740722340333189535993,481302395789063391247842778750925999636317164992543358926863378614856848611581,2700651024622568841394661654154507363719422,271179956122054274515806374113321949446,36348613544294975410161736666749269,4437086614293820249295156975959,204715715923878001794837172006498736473,258740232771953661839808874,36348613616830967290882855793105261,27341341819169328790467227894782318,3724019843740301400874963179892,312388539039925561306543380758648265077,38944762031595994230822947792099702,24015571418791378817263514471897467,1644360053834293193978214742060764708149628,200732819238886146457214738907034753405,1860302161371440558948523684620140397770839690329284834192078225237640555995961730,40891804034950016888066559675472259,70000468039519685229951357849496563462608772277809829025105811397548054155396414270338055782963190153,9099738621699757874886991609405729146024958347,40891873368057206489992154441357711,116933333969600480352173641170382078465030152788380,15239654604169511464110459620606165661000004749237477970541532947781732746312416336324,303082807343626238195071916825347627506,3169277634155644630609611987443,329668097535028352350492895297073060340,15239595305954841058889850978982103644389438322199619720486544711458966014431152151038,14273587736325153044329406569050395937889851903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7740468571491081581276682605427578756218811307414279847944724747591606020598177435361310078206726788834745950635827354355124610545444778600637655546168135300164390034915218414403446358182761747925399763338996726290379334065266176610889466468091746301117705169767852269675543119889764693144151834209917165546676910030759664112955971907656989002703323743258105645684921370084342772642209115020586553939901385861817681449696350354251554312918178349801883639904774696648889435680628086413920665492226263718288309424655544274415758676408513868273390179184942018031654869938839819457650229473977741452783696863355037669888509684812442094163802751013895153669560165612881067109357461524835859446792555473266983217865019132561938052556392938883988990978613749581290822433962091652244235241164972002368512446497018389470519866591348174251005004233477678152992803224407111644428421626274633448309907898768120728736654437490984839421827823934739205799172041143744398010268876772412814895203861181352766346223226290413265955203411868534389141384848617224385628471156078126498868171662396893424601963267223091552200448868377234947386561081606816189835616912123187309738928280865423870607035314896288294715411870665843628403846989330490349646559214916067349463521955557929429901855574300055789129277093923569009366145830624174752674242969846602153659153117556701825665120689683214887665894897168470825230531322085964571027480727834687853990624629540628992038896212753444418479308894987073796980038348711392776206075017687790393713829003206207464632494925753870119825994762988409365634179718132504277691763636740682430466951732606704297235958046512346961120439533594174287328293927992941703408659232697106209751029005467746523359814114396190070152173426228786565547829442909931271967368355480326994943887184228192126631440524369187626226953529518721290657711623582487284295339758367659331797357051225421102529068174461701940737045294807889017393843134345295829978777036329227227346831255997159389396817051080422917699249201994046995904000994601896321757568798467563573341251235434699569600384768333336503462980538844650106961477597922861872519114331406169940528814509810663574435454385547211062939582628153584719961826742197311455345634621972665667763368213261164345879586955202966137366816110465011687198318032473305495844114755259900253591707846118041195043882058671430187316506601766861535688937901307341675954508598182901189862996217784200168127721045950759388618222787227678680887868714069927612345735747891663011180779579372039262643600842911290664782478404000430770575973730077546517320358547016069536126917808196025482713701434506973894985264417108593473427979039160549575365196055558069955231650168832306127375228342004522392981675181441121942071975930208449528609135874660265422792861905959453279832872512440396304466350300647890143599293571997970126602572169732362174503395485125563444368985617037947998839830277760920135084478779449723318281386189427817550386892201870206859904387899473262618167914092376777482130975712981724682616793596141522391306455340040626694233356991269160121981265677845808773304264081238847529458185701883354786203187935966841750234676833734723741566703462381585196387184)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1860302161371440558944506045270349075831323980295802714826409462955272114656090635,271180036964461581656105927390750480909,329669314529127012267511116365095770742,4991680133381109799686920510108,30506011848043777960023795668064925,25962742190879372838667234101861022,15421794634203095940982173391309826104277666338108961388816220164272769291657588873891,40891873363221060651772470755105445,1742442454764204881596593097510663636949691,14274088619335996136739944808491782799710493374,271180036964461581655187122689432394431,329669071140206931710737561194981759707,1377623211525640155480593185997393529936783,126335341643391761948525964421610095446242642641788611697182475573632677293100742171794416,40242806545342525758679089252146165,11196329934802415517152000113789490777947380728,6794577987854740831413374264273098843541893816443281488652557768989691,301058098604420250374249468,8378056120748948019297337382732291108753176151653497406844579963101241640717473134923537325333503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 466455649141850562455670953173509072000311244429938772234108006585557579346907251208074242508368448394455161710821308019032421010835624527289178110120782590852558459205395678006941221426329462811584632608528947221847378825495884508329634783847133635209099110695391855538757068552587262301636958517976812150095679817088359387974752812903612517024245184451770948696954235826390675834629271665537119027138215210941996309737813329609796941777296037569264430657896898091911651429420567709848587112853288215748797543214443783821133075161217234299592915363987400936122452548367185390481104564625675823533498577506169196509966158902063510328075257558880871148233625236883111847051669927629949038365799228341765625042698034925647971830562805285324819397755009177027712195572020017208895829728213544398478323671357794849572567194956618037042108162720617155445120070304090236671546768999064523472356379582037627586577619626055193515411611926621358541466501941117725934961281684097900442009892438813303523013059081515420784774367102215296751123414761849252765914913744323170636443432015902070784525675152916168014645116855147107394004937258248040104750070153990539839498389260180909086891155058971599154121621792647389886712987820908299341684051327350261797072445170235381046562831411184738947911093854987732496018825774865730338320599422212962027641707847072180519426673411300995091786315510693327653871922261702049911575876872973188155476183181878549338181766259162267863854485219041844797609484184920814790102914906630015495820519977023435980459431587018949448527674266461502299952868498834215375329999132699989720273899193958171775213649939021052386932459476327924404428002171680445901030140689148296719943034062581267694084768524372315092603434756506116420671100544242622056659638136419757144771098599486007388412108985638283266236048036785318197123903880451087186907424912456236002402181673180527420833291123260781274189724202325562627723323175123403045087310101833290053272352527526925331662379400939733948765287545451275506991232691812608826287053017484103239166761413755724593678111852661911194051473663065963795681016016326094269143552748976549699878722234486083709653989389348294630916006763217804841503565701824050783351317079280258232543192451337040636447758220609594210393646716312951803257845929920546810297328452502548452529970502029503281984141947392012933098354778845114630360860343719234314625853518319381421988453004337729486481541944929973391555715454255973260006274736300587816321603115684056589924317179214574512191865880909029429190788987220050428971831018296215400290638316483668966216038355965655611027659461474666888311660061970230550370810315092192052336888893131979715722976583913695091495371579057477738224634173076970717139887748518604263660495940128241525624056485123370754629234298088729896404445062664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [265862475835275876673440246468148993058,271180036974392908297564157524103142753,271180036954558061341822885191557487972,33103021987555305858152680596970889,271179956003212031039557772898600754576,15421794634203095940982173391309826104277666338108961388816220162796957677380461239766,212690516010925636151978058582066208215,3723874771756197643273661881818,3169321147220955402031869730267,690826548426544785282578831232773529744994696173861117980569368400862986848506469539534613431314576468373451648900576,4753995645838190659735691206113,25962762000337853134059480454012386,35537218121317955232211248051068388,110356576607101794592691302802657426512433333411302,30506011848043777960030401059364327,9119512739005316038897384359822806269099771213058951764917053840846014306917820483432640116045500798417870315,38944762046103104066176495039061485,108524213413721979672592350405842613943800015461878,30505942510100884917547477791120887,1211770538553933253293811251267307854823296658137273462851677689744247812590518106428385744496196300414456,82974010016123580848242424925856540585739830345649873835381157928624943602715525030556163903447220463216860700155,30506011848043777960023795399171580,343615741572949244039632369337932783102,36348613544294680280292950354697727]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 58760349363974377396457496846060729566283271901258556376989396839853131412096263292386241464945827507106794926119918278477542537519768675674693472137973186356505304654085442613912157023282693555712172020648152593062025625352095206250114791628871674777604715405781966775775116673951728355976745096919171957469636969131677567688678220818444801131531060048060439842285762783672057867366405517583128666473050232270312869401243949227230982726612162327148044668832980716144149177926336441668529525424736272941783982495741863879291998960109303259557648413490699475085423523387767586331007135683283111833868600005746497658135381514756628239044848776569704352372408023314874939124767363481106896579764897914675282908253007014994432139462038955152464250517572062898871116994185374822364445356338350359193272431652152187777157721751201962703489417131596028843579637457698249082305720615644044752934562643873707441727874393296592876975709930814134864648465704461168734972493754013522755530280471904794070519936257569096762360417413224522962573403626901151677218212218476725039959269278201111074416855544523789184648468639654249539324169416922152407498784033233881401292784876008495391328249307191220942355929930671703956298448136053976178265009487679610785233145767990749268339367936257676217430627827737700758913081777290818820169472816478551111992432126499176777314833902894081843961681697476650753426208310050808782590566685702143403468688333855031178977631592456707723364422789736161779178353852280393797484150342671688882287198109595844777367272212477198016393123174229393329838952053017020333563069240373690582758691292413901024354723319304671302711514127967508675474077915652033529573502473383049732699185416374566382265860547767854645701486435811190511603292457679993069627880404333319863859468330337200411135204573465240830076476734782636672399761762874191800626943396623767682542941505984333371033569299591145417464007572994446546658023680409640300782829041337110629776331114968882139892731118347916912440220422440050921783679334472004108238680662478699384115048558941137416340414315162091179447733499654353475904850441307790470725334122573866419626568576036333685123154401349102816165975345362417486281886998886533200612077479466076735807425221817040358632205667174574329203146461237841594318527047483792848217774905521339757903763936901784120771453463920775416966653662877466351747690552565222912043371787108133747897633301731452022464632630139289153573642016621442373371624749750117664685669375300444252791829368888925997628940352036852482299032514924936072492520937671042501268548148914286995418297170689929459005240886479472364150468334706100647390568076116929213510326077897441174390795287479102456581385478740747888621635227008129934055079518071328351532273194995009989497113732978994717582055245782717019819767933121524141557)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36348465030176330186129841108852227,36348544277686380020871756803513877,1005799587227802531683960924766967008064160680210865686,150930213359806507251379681868397699301581418667538934955342335314743378223292553792645664714755513882,11419206704401200025327748303118594524987530784,305741587804222453913786512211288923681,38944762031595994212790955485961845,1436889230426796463632891239348912034877925350083239639,10129093363036833711542754132329350968420581736088515550310782756191740491343131537887489369398722525933969119,200727545178482882498184913062997466848,150928678066148571729825716101080066222888823134636491762424147264621855169581596674639784061408747234,271182714648602611815201425556213866211,303084186616814807565170953410467602151,36997412994931793837440328041504489,13247590109026603599925230695872243421879049984,4753995645838190642141626113793,9913349778684469736326411952378590886149990872248994238697167288336798450224708784677258654752517,359086538053597608091557641,200732819238884918937041060379077353229,1030352034990357922710000995451895782837283128034729661973935918398536212990333365646633525517924501135118,9101267782437531988392512354721928027764717914964676152277768682559804535684569329825439993070652354554076945,2700649031429701432040067082838309844033300,4536115777825355249546074103573,30173936534542226073225822989314302031200415668849607205131364475584362224898652872470,37159692092101738334143883918810903,1898642372769299568865727329006222560400208033312733257507599766240653138970745863471670337304,21905774902143333542426947486850841,32291636405231357677767748917239578,26449242675652024806357864512855835,23853123972658047252902510973787932,203386325559850936588295129537867521821,40242687689799242252896064964665119,4437086614293694133112160034592,25963197755239945819331059543711521,3169277634155644652601455583010,3169281252668745956693143199523,2931508511770089520916028694308,4437082994599965161911707770661,41216362206318249093302270859583270,25962752096817538851015081432751911,3723874771756197649870732566312,3723877189607836879129082044201,30994037522091017821621812698259242,5308427139790646515001352920875,5199430377267353556949168987948,5308429557937433653837638606637,5437272044353652465894066200366,32453905642403350847595833983246127,5358043881839388128300522250032,5437269626206829298261298421553,5159816296010221388152397012786,5278658539781617894542712938291,22068687852418981315028874801880884,4991680133381109799695511461685,68633035769694881764427152137338905206689090126067513217832036367695919792860454324583410765733666614,25962752021863695313028312264908599,2931588308253061875310080958265,2693952182761000181303219724090,40242766921589124632237455900679995,13247584645229733836846057142770467518093041469,151203619688176198547962150516379210860672035908029615041749055032497727616280480494896073073538211646,20446610168748161147707222080233279,212686784027751523615891833903737511744,562241828891841281668887516544244735895068955304834588189629123058571654431663076771579118953799316774721,265862475855098635551324661907005349698,1742442458415038590910637794005344580050755,41657524977319446616675792362226858838780171886404,1377018814961397311337922372282001047773227418799972165,11280538132163766671033091220603794473461703446645128142662,1377018815095212671564847581162046185396555404418621255,13471261792859105785240637401434445707944927048,163706025371154781616953599482190788302644208738122,84326678776973169892082685200117553420596121497707411048617583850844923740776933579708104842755797198295751827275,904032306555553959089378686600246694100966922827079500,43829788191502278696782,55635704398676391731023,26773830569670458128924066040618832,3169280052007283877461758484305,3169281252668782003083959246674,135891329333265364749690657255393360091430662971770308183447347948143319082642861663035310338813828947,107872386159347065404812297706829627713147262336835170689195860,41965017434389698994899431035885241410077246356043609283158967218520301397,18056796278065733036587129525223935830353346138742585660106985508143180428370894569854082236915543,25962762000337853007934499752779621,37159692092102476203906832300875631,2482865657495024521249879846918316976512881,197404475188986742893102282185850265477,9913349778684469736326411952378577722113532302600656998943706829532758588337783716038351865880563,37484250253795317373506799905513461,3000389428841101891937309885671094211050494014886669115623637293515063556927229854398680357513778655187566841747527682223500341387256,38944762041267400859782167568883706,108527782104737133354909211925672887063097813245951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 876181852796525643091115819678680772764077560987153631131801607941624500601180050538925017971009468188467531869065233992309435329615189956185937775730623618924995929179442368612700459218989126956903548637176683717379255490080403032556773431634159442861156857920333682896724652422596690524696011657783343145280957659981167706445955716707924574608725151446672317460913508335027456922091533366188332646791439078845252924748428673872188196065743250019866863256979881585868046096616212757692724753509220120086965952952118675410562688408191717827003042589423119508362321055889413538994279974750588991595505120555306101064694924429016308601271487203632336895843234079274162564004748991002330807406170403609976090340683182899829826592184159875522046153690203832818052321625467601351023049842720855486227612128946766026002344035387575486027686803066413022120701530726154532165726756617550974391197441756415116742509612690221836861268253354520430365455367299788336918471378650346777861896194829526108268984140604452564232988565706622839099177320111253017637594377917915357313292817721355954947173158207863849578251949031438653209090605112926207519042745028697819858512963991718162622903045470854860876314116978899561580278865256768618094266216889192635113661000939512680128041143409691152264097971683938447826737198471640767740437972919687253693322280688078815517935126957790159751323877390656976535374670223514874575541114764195429032591790687113218193327407264284551287160941697296990083894001673981713436161877541048415084292731723252843438237947242555301709049243150411500591386865924754592491152045983675911299596995090074587709634774388147038029382642309076363512477853050718730876238455296901519982769819105086802763309121145683341390429343778188083928573780393307570221783539171601047154632963599136747083548992039028109127133972039968928386393093132140198045097071073788041033133750944431787572566790786936321417463613378001714613006829808759527259776390945762442865840113685432131788209686209148337053935060289354286820339329269890754352229100417311949776887575229475040191910586648856006570092699666524063163688658511952004901363099350476919087835757264836736858274858627870114282236132346646831231700300082929481098728848731517588249984417736311901158069377184287470320624114293646031391407256632819665190182277789083166781574695040998138377707784904955267394762786627345374354068612312301168190355231572908357374072498764163687338189517997375685598577339222688570550183069205806591899304905083050727399301036386919782190428814737552512444938221167901781893693156101090571855126437937277975864752762949288413949461572373522368254043840322854981177738629706715583817809769443961520808626559451289869740166636812724275341267289732396796126072491777748507364276892643560532004223103717018219466927034083022322929418956042513072559969507106888869335857204167007294077946381919537716323071439920472279853531720002069014380334108457669438989440052900442063271569081296785180214778716802503490905436047593344186840133117716858252579231073787010045596082879891214921316426588038989128805643570578386140997186561669193809122913026462426170385104641377230154462364750466163086078988019324513)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [43893095500582367861899587016171523,43893095500583696027472894103887876,359572968685800409627670015769797959685,18056788124947745402055133153565453601246444674853879759645830997826207162883039130981930037780489,3169280043742926342063968493579,1210125705405819059610157709030585689995505950053373517970737457797817674337613169572754595980,2024938603241225551808899733058564262247841729000141360900465915512527321934091530790865313935,147921208319571930333635658032228574953815585543752483852382333189626998426250401424841952263231611024,573443287033295723415112639653366917298813702600342393712525691747391386904205964251925549701997290168466,24989711405600417246976269611573397,99641144869444530943435627170890987099640912326411895349715099,16554942617142278038833872965157259052715701672591393435922331380097917957621223400979508809015452,24097958833301447425773591923269791,388070205934956382462779554,25962128096456084878763556424655011,8825944916158887266744725642224443436799204564523910818771393714060291757842487564692013828071411121305788584,265865153430275555696502343447651557546,1379937434489465016691164392651520443391421878985334970,5031294213900246060768500818108,44542201954304300019425623144571069,5279133646005376947520297607360,41945746405877330293529838219370689,81345683651,38944613459447138651717396495081673,1547629763457461005898489811712678171299861849355526354,679722789438633778437462461349659594222635789247467697663098809699735346171292102202765240594739935657839903511781587,101209907412,696981374021534851088436015905430244171990,297767842154864438412470994213272985822,1379954972642601642781736483870731659884314607886049512,150928744856491126431733955633694449957952960170153116127960657293221898321274157892519444273816510698,145740966355225406009420526403548769206525173927075136914632263801011378157365445179241977657585410491,36348465030176330114072247071154620,5366805707546520293976277995201537972455114540512499737668266986487713833343324017790029556875185510852700849856263070207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 398100010086351025454291018409143342779740569523976013263378744977132379278472129414587209341913862197351287067703762052222390693648264785402959805372436267723167736784491073440866981871311612839486266350610842504821095933336716288141792673357794588863460744644746112389174077600198167057591565007330136325612393791332849531810995071850792659617738124862542015816010602688934316637165640411476722014773565964507678957879469441453975485289736942544091414691292884742469420642551768983151877116235671526156184729212873750264151318453721939536438958285137151339764660583225450245433233950233926293002752652787711824500362294383307777638243889956781681477435811280467736468323733807225723107371952883491323374175506609361418904481646232613420538946993015407824289704116914320000451652315118787134788449547822059763414753424173606446311706890567150614377436598141249227906829465924560773104012299255675118998883158415911311984528301730220589433798446052989569832516557125440172373920765167406286634247290923003957340445976711484727933563112562335689632594334326530715904286878563910267111812250553718565450056743200786005655987241196103035992767762370889141177481537802967650785162490149942178270209161469279104637959000437809985620617675397593546105740810478825594147394169289562070727556148965187240710105735535360655524728378356166866471499486434059992493376351634158687197230464825300906971673247046691410509383604608567332504976204727202580309421111766202932973195272532855819830540146227411393066883400627352252540344235684950812056409767545555111013003155767107455681220762177878787824414896094581990493482347364492938992603926842928845489299002805430167626930442599416894083047694251975288860045592878526564157197501626163077951608746496765815949945111736520821256202684272048308107063968897007082284218433667270155218067658125700966667660087712842422624162643486325552527852887029727093594590598138748768158907472618011661399833378475019840847129197938224288489185302924707921476420351217946360458180105816097685272050198495015922200107910736263766734141997885796782264926838778385622235443609546113042281948410536807759618403465396593775016419146638820897689730326773443211751194291216754035832522232010063302586714192942444598176934120040507483299577681558610222253494194568326401514294626550927701237675017178843015443910162532145246865514044586570175384756609744421813069171882123612264025474609973800643094091042342518193529683796449410853956698455706264717258832484223016742245903093666498436549494290199341057350445185163013820793040046467809451737198338307586709598733201641375452135016443015745547908747123445065888394575779418935332280772126112508020231642652319112523199525775616252941338759957944726026160295846307953770210021252010433392354598234485731011233287286394127620893326553229303913913048302649292)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15386816557236548102565521837245739870260593814858337765297148948259585707024294475412238424449642,1211770538553933253293143325428642128777182693492635911706145244200158517018455264968267504448886206997100,1032609824551015182292903662511884811214818270515052834612713168270648443494293499325100399235851408745122,43893184654028370315877685861262027,25962752021863399894898354881602296,2700787271465781616949275337137376932930350,17757270509598087099471919387567171028084744353242549005021303798897316315632844544669739055686516,126048701071741811089962525996771958500184967226770148557231814044458200972326649296562295899875812218,122778269925268863730902738883275895556554373735292,194752810016266524443935567457752660329108041114496,37403150329567397135260700890538914,4753995644657599039016400855971,27909794084459067988513205472994212,15421794634203095940990400914096432134488441184021748141341133842125125576697204286413,126048801236881802056216736796215427763884747688627627804304573072263026724799530035170265767396615141,11304576122974965406248504549667702210473149773161414861802,13512552772121820170242632879302956806252529770699525374081401835039481341654348007043043246001777267489122301689184562682566675909944803438058644465,4234891736876398040468226853823420454602519472266498935059522750118884205676516266067248158053285227010046235410041655323541575723795690803972503548092029558094274054169599]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1647154793384682280775846866061414135918746732524149749945632384672158852470977938421107900106570857434770651192828537954393853967564461863103264968258012415404876388098975110669234562995407832823060750254430485990592220730102882666901416302092500606194116778432840638207151387506988671572108183554415156793124936228718839409724857639512706701380254283045205898997655084167494000108411842178032114981137491637853135934198413357497377135511812921860163677857201882944645653410048207301007480302313043954689137082412298101491629347452673589671525613831163624270069540295719467374706559705039386536328564991431712970404462278934126619876119131230849861584503572079656640909912685493015862057838172539499782954804000372977873255488848989488287352416834360846708258717254711784644893448466219835625906033567878711883713259180665148566633539478251932194981831118762898318574528692044022328501857185520932358104859668861442877077381019454493247125436004473051967562760515288607340083286676598544995811505463070372978809681879268616330461665219293469534989434708785756219867481002761189539710128978758635083109265090153758561846976923337979841770659308917315034707829054608020878489591726058503535236863405552754068254525008236483312214291797036174749985336728892238571435518599406672852344096344003408302812412094234521411995685203223722559289086607528812162389083639948691477172471999942030390376902384426723047164234916160322400376077454418544688276885097367238922193204986586799799907028855474663504967826961276259769196254125263913954072161907219092065311042224479069325982841747689230556103501907211282463075488792765752698417916930067819722194608276240125308901854128667424992436315344976252906621334201072856018686817664424640152903762355676574346545594215598757180521874729055269431625666847348344634780953043694160693500960646078568758888398856101393943856309841952242675477379742140986534596842749650985034837746672543132152124060644378715339876511340827713263094919704421134812151750810088204571768213555321240320290593746741852119080867888393033266271096603642517880660657387074446983078927327629578363389298324536500897853954463631753601326321547417409182508921542368767593096787449862686126146046704224885950821479412747994190610167698492966469428461522197234127525215311852425272306966764890869767652464018674500527773551533657560431477030883739108949594339683596678483552128922760024493191481410667372067437562906854402187135281773511914607032439397626445828266715576132550121549180611644645806002094967116767299115015482708548342006829135625312932656032310097154600412922990265965621641531533729811539734878181937036432037055103758208249736631186479818876520628024067461306283225599591850377813810584949450596310486208186178185779424958490142539135669943525537082656967317904690016)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [41948588736767976602444545603511326,306407581213962434074981464037046625313,1878273505522039563301455032769075449763011152872854836520433875114845081269972603866708026454,2221506864029813853147691788967612498322519,101210694744,10004957080579271845411974274186087995993320351636725572697,1034939118742665313883318929524136292531124872605467322774253520336083754738157610865107510390,27988434030788280868441428344137843261227707974915950243723075514628094904042793313453,10385623761770341198625959405954223,666208711730414898560291708923063894723577548307786942407108332123877759605613821011005112840306522121466325151884464,204715715834702798374653448307358213297,147921208319571930333672723260918579301277225818263856273884871864600047302590715123594894710801540288,26044337276614420681155193211135169,126335341643391761948108055628785298107155581928475243592327977548561128069365348639548614,291120891374724475140513551587831653581,1075147476746760342168502289827155837781440597268204276929720879748420530394819364904439048531332103775438,126335341643391761948755199665106172365266166678707911083078596914407760331803819237287119,126335341643391761948755123968682659501270246999041589260273042503513535199564519530669264,126335463134317128149374634943076689437157024028126812286865211938397220628959622110225617,126335341643391761948755189792078828438029913748892815738975567017992566530324639145632978,126335341643391761948593364288277972087634946805161000074191887877230284222537491000960211,15421794634204200247392162144370200786767900102034688600493549300364661339490200167636,126335463134317129253681016958252275351336797627414634539118304561025072561764054922798293,126335341643391761948593410366021236744789405798740507266727684358626935492479657300829398,126335341643391761948593410366021236744789405798740507266727684358626935492479657300829399,125775394896283925565670216541086833426602525976739550954367070112570493943055674704546522387433235672,1030352034990357922710000995462751953770930813249813035555063188354223709359198496882441969620991841772761,126335341643391761948108055628785200003495723685558795246269067629549795476018730104890586,126335341643391761948108058920196343420061644641072969098533753404238913283578413046670555,1030352034990357922710000995462751953851810653251264954939064233615282601380109930150063687064302672520412,1034939118742665313881993740266163444947249561991267212801040652604138906878194757095835935965,1034939118742680137081317835628799851357690098543978290426504845651571332644026578520313537758,16554934467505795885399266291008981877461751848086641140470301575038177209462635889041053845660895,138898899253135115585332957700227292358440925518428400625123535560394457283425206683355569499295294688,7339764534965777740599490447264521789128645908356215515064587484574172145799002171510829388194404398213997793,895967350459689665600523736238344944961992908734889574274044205553921411271479151349778660615233315382498,109371014460411336132876407314995731535569096409873071045189356172181133341842733874909277283854427363,1075147476746768491307054100591074527064423563686524720591154681580771520133045394915619740020523694925028,125775394896283926112060668390676123118298979139785750512110229158473275183856185898581682578400584933,135618023157807479893190789455946037893819625994523385340926299265417111878308089294036662319082218726,895967350459689665600523780701602586394245418609401184257058893301128563117256031509659537214654715634919,125775394896283925565670216541086752535243992623571724658237024775777019496743256023394020033162224872,131243521716394573850006955159201113111582148945088544010789386672692414896682463859266934186254116073,1030352035057148260788672307301922581966642882359122842992867577883643444012640478115323333183326228948202,138898966006805054834331630054584879230725925993197793635306491042910583632692461855574974021303903467,138898899253135115585310712954112949682910947277799597242667245252458356705630630726520611232825844972,150928778231288562695953993055135370598867010203315590650381390289047741665296725533185586207171650797,16554942617142278038833872965157259052715701672591393435922331380097917957621223400979508809016558,135618023157807479893190789455945957013979624542604001339881038206525090966874821672319219008251471087,8478221260740460641790330860674022908490308511870947600996194812868100685171767099229650840298736,1021393056021646703878478280697713657455356717479584066026632238505391551940045162977532769280822163383537,4991221952191944512710008150484261401692675556042037479355312101149216737241834405858738407687496645390476530,69149497584754435400024966805882696844294596645318484355672912878589480789011653942084467344825556272641665508595,69149497584754435400024966805882696844294596712718351023549491413169545730736495258151566580543617687951755027700,16554942617142278038829349615572902126025014153719258680904639309473189981097331537993628699960565,69149497584754435400037190016387176580385491630213436918280901889863778001210905665708547418943130317945516958966,1075147476746768491307054100591074526686962917782785246322848999076416258478292861739964823937895438066935,1030352034990357922710000995462751953838330679917689614089643253295948550675265596118160031036301931291896,1021393056021679300930312317007111730627375972193322394084548620650207850327022896667351824037615392367865,8367251914929596833218631763256714689291089982312001172646282835934473535968131400365707514452603230201423098,16588309264942060023912719338232042308407748490825397275900314554472505919614468303657221859943675,4697654129345215395893955191333766281246238290790215758865534505890900742299449687133348092986746431309194492,72302195819539203004751430166459306900666048160771882072804701704815636380687075173593156182174398579743874196733,895967350459689665600523550968286852533937340969802998006565924368900048761741488081193475336699946050814,16955432037736220127169030583965150478438067141613453326569924996120698616031331215502010300343551,131243521708241455376601468490930116523988369399785345162586599774547296986578194281955408158988018944,150108559209494933224314286626900179543523875807441012143932131244464882643315246642248762320023037185,1021393056021646703878478280697712332279618213690610918861506158685975235316666789629503319354515778544898,131243588470064513099005627513558902183467153049656397023585494802438593524532888085779946985339593987,567683404886579903490063703733097231707554515032124217778790006467658817215959292834305235115286219973998182163129604,4650379954429285176828152168890249702148497232987157268783873593552607631033388858415457148699583242864246401592956396894,15386816557236548102565521837245739870260275046806371600653542882634498830505258904908774691153276,1878273505522039563301455518077734942461499588270172729253943366873429085573528580564615013757,8367251914929329798172494075475670282647655289306120105186517152948884605734585865846836111471293643322664321,348295136550352509404691742079052195264,15386816557236548102565519849542791994577904265596683264870212576715114845433931018101798236956137,102821307882,126048801236881802056216736796215427742492585841685352134936645463232842224052853659089517513250285036,141367099870178378799195154884546004299966965916475411457649593491538549497639522833391404172248065535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 240300214619914034497432520953944579025798732288594273483366303459639103882040627897018150127667143529280542890235992608165094142895601995201063015398051259229613791677016638598605804662088013985223761951871404519699811113656576751152800465783078004177410225363801623430364002807317346973364199796431727013625839411029391812159379405473220582386494588693311252699203621927597398505018011576852900019707566121644470522867456976207123749716392462861639424305141566223616101868290270143901070686931582970212495894268503659102817521732262560198728649749636871137616446787324114132735318778784580869853665280807059656511939682470777707287950338051845440098057310098334010197567920755467256734334990076824104636221389410172114996301559770576027666807434916851119779315723610315561437689722829939950765197632578491514061815233684578526842284675701621594974582860438328448967344760653442397815043927295370034884979024186048938701257068176565490818844187339334792476468747887914608530930086446879723097769482935946044364028306219139366201046424438050439812035307134153905408260519532296073496842420874198386614678413426235948299310141253307150130044801175566464390930994458305797603462961166995671320047634210508020063234204669569322558810182486028782710748729094212905197388733739995222376697908637244629045132645343242962310544804824633557545555371071703135498414651778383920520666541987282375802053811907983704232313902011781502385554024346633569633597086988235884779262447197493506116182803392015535937155559159171111085410455383746294336070580607637102270837650587828165444860898105984938803901131431385660634827671017153059758867045250178345789993226595581161835074746769638608550853274669152808462616367864894110805817882870825598377281795896150718435750066668719037885367491855595866063919160341318421116866759578174394741949567639984019221214297566445882117083418014150602841623762949533937823397828043771272694697440749515072484999051297229755607309046584422545894846234133422956107811988788378748003011397968054770199206773357314712459383984955244849326235440425717628996557394132730193339574367820282921049995642542026644066789021399885762051667098984151421241118427523040913449543286583435882208254686571905641199901873076858958275160632939628541765770249838255655586284844008998021164100075805613381101147386002279743707786199534638281262148428823036344676021478199905671924143211440449575096956912337853623159823253890020686105467282609211707993469876153793464251497055678874177523339235454541434059984308482992050596196504304733002952580059647037476191564224405164012903913614224373807679574813484646680442475393469822683719927658572220202300063435673043094032516282341174759486235829063712063907434025144351292406775594648988046708461441103166984988457101111762290912063093674506791853075664739914139805441801827142160859890495895693732899106851875150768339101005020407527916785066575574117581583787386377160052829869527992484093582417223359380481170668804494720892836490638822843999775253415947872049730585663816255440647760338632968507262947068431960166177618911511417718533)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1021393056021646703878478280694999228224149375904241126285022133503044340585726438626933569153698795464280,229281433779545845129572147554818780449736341099773519184536078950601984419373482757957285,306407581213962437911670063974922888873,36997413005813602061590875504649898,30506011848043778176238361639626412,135618023157807479528903316883826380752124894493594936384988809023565724997760466352190982572216526512,329669071140206931710737556789419058865,23853292332503390064619897254684338,107069505615490646057078536305330157016746695557650399604352694,666201497007600615977517082065746144301091224946411357181052466255398307164961889016114697240339994589339127046579898,82523053139770924912145112716066890938783945261656987723723343174991618909449351177007325039446905376677602371259,23728934877907250036687133182407866278515844798,23418292496182222813163315893399616259304302279,271179956122074826550266030353585809096,20563339771272406970668288864258657263114364623,960911027232220818239393647272359377425656651473594067,1379907833460813408123287750759548678117379733241046742,1595520254550901872460393870129360730479366339158976252,5120677323338031513768032315221,41948588736768566970303702254069592,904032306555553959090758058831274533177857505946249050,42597625844085420423870014295222108,329668097535028352202810854116779632523,1878272012945142553594037787595624338028521236589851472252073511568086287114657158331967317904,10073614885225942982439588954620252989068402442520786094787417781078275166444324332580276157087694233408743313,213346448285699800662161996189672777622,43165533312987667195740537331230642,15386816557236548102565519628525149217276959225921876637389272793683557133927742802456969151096785,1878272012945142553594037787595624338028521236589851472255398447578870372524120140510052591580,55792861160075298920842160516434490611248470461864412577033868379582787844700708588353439908902795123646823078911127075692043848778337129375183305239806209270327295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1473704509415984756808499392548744938199748003833926624139150995898946901300294633252078078378497893727800965134257503041758844270497342774611940870792509341824151472627660993727872892495190098696466946075483703774242295604012531056560712516840966879595742105483824684266148844073292464411066260088247313568021905297668400819912890492274720494459264506571523251760040159905419228641772080168533255780029356224115522649917799835413033876340062446804705521923687970396436603005712164427402514908656125508629056181688448897795374194072279997614218924719099174322968926075753298061012410416716616745944612181559442441550834336747254061795214065723908273982585884967195673150151577884464608912786880134804028671024763386324469463899713267513048298376612079539924568713340089213041862675642308938711438723788045461564455061431230097030395605313395826932730593817403141166792124526146470127380323378127287473261270954299757502841033425973679619444694866854701107621377629412181462282730586789592458005577868420793318495201817284801726715664697485669566239175712451048670153347031793858708409432345964643815869636374254651154710042277460442812457003772090109760374268377102457110559211659648706412691404837467073671914333297660589453276660388971673963104667180132942575965158734135191354618204601111748999287761237771056065254755627378393652372268133282899538499579992040070694610897672383831967456099583824893265668107382593657572810588332876191857621945784171530372074869915779462175728131125319937691283745297737727249584252255959581485307285296360730049480562540733414703638778845485091909094151632854338740242202901676656568073468329909768532138079670348493990092832326495611622116824721065785280228282749631440468153943964051928200553924456924472498590764993618412821257533303357313936032068617385824911026214758177056238760302923464567021326310437076191129046060943110461226359966480536270888048104911514389800435603630316298496567479404328987644384419943462463045916995406812433964692509683267479581936914011730500074239657544482026344428303060590624733109707879259200079056948406752694142549478036397351208247680135490423897121266230125574782525626179724769853401507402006624876379000315146729944511698364715279327442999152966177153591432259227202864220519614911077730140165858180888792430603498137790000822345150156098180434942621977227948685942746481150560761812188185338194352757302963966751397872015872272836899022920258884768301063467183401234895176773200446682186755886611088766126664196645868026421253647242444559009228067914129277541855056099968125633553206683862493283045780449217550841850650507764922071399479028801474675571632197243810831120666354816667185370793972869451176001522432771679619960322921803654870113618478495138601873653668425879724986502790640698768518840237293862218841197159362894523436907409981359225240981948002861777)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15386816557236548102565519628525149217277081837539228912402019166122025322502385489090990689069076,124681769533892419907040805748901178570689656071387308342183474217044933941630334929109868939845937173,329669071140206931710863664183571392551,319052122287262183822768653893456505057,1595543630771462623844256757371095052337394431509506274,2510136089319881863863256093100890585671911,15386816557236548102565519628444266082851649320075436946663179339763069909220432210098536044407169,15386816557236548102565519628444266082851649320075436946663179339763069897130583465920514712775045,126048701071741811089962512427165645109222990641902234017295345366625992552561751450685147651625822603,2510193918446083894462634310687214082369932,15386816557236548102565519628444266084659577231484153281660633067058941321240829510705160325802381,15386816557236548102565521837245739870260397655429106931572281734518719283561326575985363966339477,417056301296277461275768449890978823230547803968285474864832834197508338067939,11514252569788721913752966221988756612059498649477994127611848264241216342767596634866194279476477587434198989684453540804546159125773341742250174975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 22024092635186475957278919506169579427515431782393374122550382681141252254608278407280445186506878406556211922634121723665925876084540102932417034170847807619758422353492081612281868357538357992266663511278372548652124580837317075973178472301509862453056285706165200934038387143911363872117943221164371489001748000712489982087241632562809616953013784721426999309995666039837476546863008506798296062767361626402388719448553676999892736520567257989486607445916953488248317118655890206725602497867565935702158490216385183752376522042468574663742976373304304777959896643607093604495493786787858775267922769823220277197639575277177330903504972115826739794799670071666373669591939039605676820563798130122012365003602942426151033397006919494633926096623405653348580547126747742170785606533648485874299698266734224076352024019783649041242220604117982410690719199338666923998419516785391468187430999870907599100002412531794839664364327702512184040095468917115960288143037373061995300001498135244787498545969773826693027339479778313768193425039566342689810053329103753588373106585255327327840350325492771666656559532010944876124689401608678866279363799020123735113945922376562146303860193655549870047711687088271688411563441438318623306216228150112847577974119815079803258216522010396420307027095612851016681150792635996466036765676641396827084234971727100735288409715390474630037933949519094967433607311451037980209891435022504410196723516521077952392662861515035399108649194243717486862443921378146645987630090397011405941915367579114833246276945561005072515850148114020524138513497569124451346086743257708573753305346089184865184029109417759081403507333694631863926361532171623818320127570755932662180005924146230513032876870268963746846882423397478750000064957690675620689256002823027055087850780734079201284802562086079344179680523608743037856611654663089144401970182999754169643117906585497787341739627684579925642957235378525468716150757776622860009841691973098167259916159946130151342595052158243362024596788208371017399432226442757332184415178745123684649355857237792173362533886333877739592933815365146445927718348406197986651305043340381003316292393942269396741980182920578462597960204397940122235159697502367950773516955946622918130881817267843248691734508213339845522250823489681709256861742095680935127596111943672995474928236455425163219944485551024376738783893513211461395034844442657746102243013234163079148364165201783071059589200082898215483551791073811601288647910395977435239347982989994724658191503330409123137254857337674101194576895936613789357107923744748990613677422947487677518224922449631585831914202447662818173510856307983981384584659083422318586597003189240211862535246472597509502733143109310294505025803516198538823687499094724021402542694720433596597069384883164395249679451450707520003864)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [229281433779545845129572147554818780449736341099822521839214687766714519718554247800924865,180786690877116401986188154424785021634,45369565803617308003316384704004390590954209472416943233263978209021598575078455691101011431726344235668846788078992166595267,1878272012945142553599007476380411391321864521357553596681321463029784074832084326527432501959,135618089919629541694127087330568697523933831843774318741062135762412020594499364015912513397296573130,8367251914929329798172494075475664854120099230396092189012223098683604918997832627279020875629925286514109133,16554934467506281574849880507176219056783310819937408158524379994158100650595004999085607958457040,8367251914929329798172494075475664854120099230396092189006236787977097540644870334204214980381414586818079441,960866084763298995719095220484887620528316991672527573,528266423850123422892119742822706537092385419266639659454206946006,8458991859568932638265571954983250789827577529245819102986918979388428290485608247099197641636190430618036967,25962742118342052648240021454498554,37403298882374768721037946061171456,3169280052597579674625787308802,229281433779545845129572147554818780449736341099773512536854636896145092948118190258498458,886073374391272400075502241402311030469380196482165659,1878273505522039563301455154118454935927862360265469054482281266771733006184077585837090515912,1032591779732568321982795971537064617958244753339704570250641728988982455077222605371196649820930072226815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 727329846638469266388662103692443058675830740313929242489297968668568698691516704745790996071097819361993100453260839100291371072719071566590687071669608849489597940870472177858851645086969427206986020790249714084664007771218128819924614706832505690817692419385198846925136480476256419159098470965484964354725514275921216949002557547054586570974727800271602748451560665071231620930850452449121227227419495063122364232690067085970504654797423205187757810681685768097098846125136859896930264995830531613483924843214029245259442888860074169940712648179251823831653358022521793470440945254504313041413049236644000155022370477321168332490366918711572203121562743180191118399431402003019127478009502617562215466195582474849337936487616803004870515429968703351937808661451537722532793246490496005744943777226754436771246909298466740374918014749570053408781377823564905670138036425143814474487716224782825291340522840673155618103990870148633286567908411550262488406214414839736148193793694853040039442759185725223220853205962905428503690583849452313600787966815711491549068658849640541361366974909244567954013475607851023977729524240441489905051266469185696456226909480080857245408769962686416701197713967396676469945223805889978313724211780546168395643790100093274572909959832659253656254921767064608757408537170857730550892418492106666353285248035669902390716592787525002357945100738566191935714286655160395139672380483364659049991674417207941288107177024257118387537543278260669249769121190584917093593391743225867865448079222697524710782787383190657242528829543100889597142484747386974228766342254431123743252757215559887755017648761487591020339520609332399557512593259495681277647400302970836070817137036351725368361232593383139953081702489851082178813340760512376948797546415640343485067248547373323276501127559048720402065018991166879158669521504019207760895312294882638832798901641726011595734098407633338127841052898252040348943065846923534295474562886945836115418048953984521509847491582473028126694106397201262886006948686490580604152606478982203565465430637864738160209155584644104563642008423038296733345857932951711112505893568275080273081867117594991371908014021171422997768128641138387691884507790041829807700941204809355008975606090173208037579673716784730019770590005864663732177778817749669606936150227710054114131221442207514615004171889441900444344715916800299581662025860768675433359316012003102318017597020931370374699847561710684861431578739323316151299813537104611126046495193388743493227184999983061376932174511567585894878376295157072462561026372534246609802393385814819410804068986228641830551273626092670073404549006780634754049558574471461984019627209772280560577244251900667790466673788932063167669962790659966155867485267468873680721048543833937407661223167304129756565629259507830720300624)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11062487347334487942603347811156493484757691556,566724052806737864362431353326811500891914847862783382059679636553447557037162852613603446368271106944165,8478221260739914251338481823604918795283700379835859885260243998196489091559119194514708607642793,69453588567985853577546390411414901326199306790875919940931955191952247459330771429878612985227881642,69453588567985853577546401267585834973884521874249501068201910879448616324462007238322716052568517803,69453588567985853577546401267585915853724523326168885069247171938340637235895274860040159363399265452,8478221260740460641790331412894610491736863426035417628419289900977729892070313229674899574992045,8478221260739914251338481823524027436750347212009563755214907204722042779140438042012354336631982,69453655358323932248858240438214030685953631184056938872591440299183269766443240119686278386955693231,8403947892785170958658036404614758354502405457547362050266676681247089637581366513168832377965655381499817136,8403947892785170958658036404614758354502472857414029926845211261312031362422682580268068096027070691589336241,8403947892785170970881246909094494445397390352499924658255687955544301836833090137248906495539700685351267506,69453588567985853577546401267585902373751189750828035648266852604289932391561242956384131362658036915,21156353386434583875477359583805396489387909962862817677883299436847267751037102495900731118288271915698719623085856192048315,8478221260740460641790332185984561145615034855016253402997020106378518243229551787306125428370621,20122537347257945199905438701464767,341258444480216753775224136719159319280958399888600256,18190299542877996268553652507844422794692755693600893209195558425642919394998264033484035256855749,14986318988001559691076626171432750356323599822912152009358343595349163188897644241655535069408455,1034939118742665313883318929491226201384700751762367939123106510236429037425486013598135332041,16815703876996580739945405455302284090326232270,11330096293039682001040569639258043892888579279,8478221260739914251338481823604887530697111276921058940845775408536894419577672156497304984071377,1137860329527747009202662484446991408725368678855814033729928090168653292297316077811772208656245825055954,5546274849882225553863759473876,4697654129345215359223825929610376203622107564157119367729976410330554568842744184965337468442100862623526103,2373971310124390039708249346681830655831257,40891873368057206688117553503120604,30506001937267399695855022266559710,30506001937269170889530869017259231,87990549363443588043315068865755395761305804791446375331441892,10004945107957903437590184418337143303844050243884033649896,4605885062281963779431526535530461923924178267327469207092588050423889310424874157160414828145697266287619305,24989711411647997950219589423770860,30506011848044368562083334866087150,4242378717895723288404729677528263967084900921883658136818,2015865205591943638106827291766257961483545649517189783546444962555668339464711417,2941563158437869562961677036796,140912771720077915987149649561845804288,11419359170177009375143014542651196351712767234,9913349777689216016428278715186262576590844705273197398226119545728135282862003964416699297541379,120974352219143707451026935364485295365,1034939118742665313884092019471499161587914434512285215828520701261006845193072337714111687943,573444107619501404398993418875190935643731189254191091124029171092261306381531381705281728048226629692680,135618023157807479528903316883163813099538375595653496822620178988105904546099057878511921560297778441,8544983082802383031949249275741507950523386513470673184093772586496398689878430719021082430516490,18824324472458768444223765541563661,1034939118742665313883318929484642576217371668603472520430784767053895571759957911351905594639,70000501414320603606795799795074167123547654411726886558455593646228959274483921766343790620737383696,5546278476069604784377638628634,135891429498405356019449879662878988068124649404721008389572055953248905355601942430878884671785119006,44715231907040337177887,3733735970368301969457898138913,18323786504437859162360845565851877092241773951737737301310749705994347242359327916873898549947683,371663516727420245671482367576765526134397164740907829336660451028178555869884193603314463047318270977576905891777236189862538534,1211770538553933253294600401213796230280751880902731583916531802933488214196563941062037179765744484855079,17201286002218911280770969779350824,125228582215088172584577090984307481973892981331192922378346387031639693372872694357847588896774401322,5124767827020669038514500908559350583552517829625807830778631489451698952308106652516821243883564587614688525316037651763,131243588470063517845345027597200889614290148552776179531176331255505522658134673338697679576114507060,3723877190198438932068793888059,17363525407934428845555467163053386,380176407186731741860581078109737386621448031897234770,1607519175187752042356017750890372275400455142766652760,14986318988001863233091036441707954222621949686331741280594521313413658039474847095162495175863672,119640661855513133598888466599236906382,20121952985144014852780750177349011,17201286002215812768202940979916182,1075147476746760338189066466070841933806886558514614146422332425434048763377173562342920778186422411701663,24015729820714597871322197948247456,1075147476746760338189066466065413296038595292659065626083297717772051035062200356558848708246329175944627,72151925796942049122610275877208665943695817173849208496270176774817023449013147565090514601849485976542849904053,2582562669392993130872510614240423452442071523463442748627732753690785284148474828833209929549425648770282007544320863689,568963797548940112507260141427002342351254222927135865446049257681442730087751007560449513728828483153354,4842033775645038872072808408858469289048968332604773388911619757769142365139558761998373411054469818646510242319738973650,70000501414317121797728250067316185366421663236279045760121980235806507959437239334645611221343120859,70000501414317121494171373561025516832532488495749993077933212739945480746143319097309411176129605084,1463414912705849023782485753829478034950789607678615066579410980746424925133404210049412518807649159625852281385029876292632042990297624103464420,2069031779405643420489653796692375054429669,1666420271406356000627089030399691641570260387492788830479147645938509543908143352761704099312,3079787396784832118593713129478734196597506403824628813379293479152078209028609611256466591163429271555131597378675849335872058256665692573418403927343855421937475517525503]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 497157980070544494768665398178600265076014769131471087337249455219240175132642654550870155917894655328151712019966988769822404791649552073178810874684933240910833385520813856649608641862641183737463341871093706159790254551341512951087081441614866613926774325524733827145650926841494395481358515606980637635694874856010404295497212742616545148827295983775714767312457296692275348435390531908293126655402292901574223837921979540470847875366282989172696772953819005000137739519511544225362787243559798742495534472992924808381260053259977724891491444725750476698772657187600413739756339666068136571535165635671716179263625823813995210598909721764271250617834570707038957597616038387605146087190809709484561983741268453874284422320512632012725734522367523702666516536167208558302256343014546831186733196828810961456339310959734942573649958947232159776896043908446632148732208158732258100023128305843558407146794977434359097597394607194161319087905183765483170368027164623120944958561752919338320617236251143078212279393003571885609649733051719208816599770158521053706476317886299891838064343810016372751591194904602870825235390842150934521969781949170994090248628713883711193616916517976027459968099560817533546873599662687579202773314791145245149218435054033340787121522948406141852131311740755235586016452499953642481456841997889779007787967810085492779492665886645086607840843028904912283464014945251333451315552117162546104997700457968933915807324565817924303126807950660997836252903953245805290323001946161050719625024313017581610385363381741640454563270974804286676558395488113667620812581794938969622529701124079891039695944371338122896143098814850677431257543996563842623856822771470442041782645220986560667817445450935464826543943629837945679639296741728565456950937782806076831206968530239128517861132452005331851524669246308958832231937467408098842071330220224846836296807135810742399997616637398185090973444717117705328501382903760974005240602997546486719710030784111945859678081614500493815414998429437941231807106872389077007556411928327035941345971102328035598531356430095697535804512993474472525079349198354576140507336063848562214286468711647086323900966666798901723220843100645976260411544317510185469672858633765073268362138140797746956461066477150097822313185732257863825659955000086581057840710043588153198925958947358350363139776412655740762770950546502316230614072952893506589093271210439950995008389698540738406390316945067961641635596507460662005638022214475106086412703362705265909296891865684676353134253787631457728123756093918600710802065226864715196638173030550334734977649017023908491305831591614787523986844608186687697367722077291647107305625531348548566635946263697398541411773730770469093621409658980652462936262717035004503052217568176050183019970528733327897724604641625219777519826968410468896041424460134087858856071791950140517967229124151879443311975956892876223847307036354367738527550684503627616492868924240664633801820447816283895884510520584057351821550638661101723449156022651590411315700085373851540147145070192621425899207405485589619585864325413528449855417658202641175004068056331936191356472)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [315254232085266467959961352824014884371298917515860522329689192819432443255516611760790398851181650253721736937844377,20100311966058355509639677404316547971281547545976548864254699442320551596,8825956118437381262537719057170282417005828990250283980228643322634983505399180594160677744674407906292117253,684686218139761130923885550658350876612683424523639149996373252026495372585762481595141083820383732502248168100048648,591068576128544784188408363074221896315087544910305735737914746951016378087840457297568884083443727232044387904106298,1005714842826402077886020987052920545957579814569938971402504616060777985526039871535685404931055776018243,16020937708525568283276546115093285714423562452502962264561438013025926634660024922044907594559300,131243588470064513099005627513558888703493819474336499690077951292623256705960676815493706433534472007,5538277075636878418373582117188035960749131620607225929136675825877096832960629869783239083617339236508909320200721117002,36347989615260735199092076455145292,1034939118742665313881109993184794762669031211489771550543687444739908782749414686567813984077,271179956003212031039557772901821984590,40891873363218994148061854039781199,70000501414317121797728250067537041249518961277476957947714845050284943446549109556050041254854111057,8544983082802383031949249276065060224236000296471731238486189947198680266876329535629684352593746,16054320655598314738272539752773770275855692800164052942965993503264585209391385772067877069893460,79516918633820418380446563624758084831656606144381978647107364373829027067840377515991772545787972690785213722456,70000501414317121797728250068751721646607433353425680312460514510285664988497003642629247381234888537,573444107586085861766989824581309599267230102574784035165340756203068261367318135991601984793568874704730,1034939118742665313883318929484643781420904862846179176902354022925847463412203248446532071260,70000501418396167529174001327537753806657521976788379383912715681464960932180273117754044461804007261,70000501414317121494171373560915088890983839475151036984136747651642144636754483762974523205856898911,285802113053397515004530094914728832865,123226861410,4697654129345449039843882066553331826330389331646014302322695486500814327753058524204895291794954675873230692,297767842154855974751142071091638742885,303281904147850559850099392366837966094957444689811106131591346133063960463141194691421121825211035659337706976169052610085629837,19982692847342813055218821196025327517413158802,370281114160007698255902988277104079944478183359621879022417653663,8544983082802382994893965946968445377491116339428412515555381142366996780013099014170206992969633,70000501414317121494171392560042432336047833525546974660332445840119041593220238892538159929711767466,21156353386434583710340977282178577875005416932445790756478525786253994315692481682407935520852859283131465484778527736836024,249912064473695289321397933004104708025,2582562669543299871852076891640915224321605444292116549293659853976817449644680407821881994555922790584582159413429776326,59194445553096054672199566318962402481816917261431418231716717336334086130,37021716814923164044201585982413569166592074828860464163740235333100939108954958731471802708144931086909959693447731666333695]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3833204081723455626275157196382867397185797074487333919525834164315395516966831107319350419515580984476242159023317518185715002084221682317372548084460913437589633245722960955736450997038379925513177133935788543374770569835645037093459149812673432832653651507822112447935483587629658944887354586107802935171220475243112901174050489950953534340837283194834128206965825981726401079630403104600947921193319176307838737949004050727099875560351647307809750497708835237733856823526097817988161747119579700225944353473336494229970811181087949122591284018835438391400284048523622720095191815358880141072964747151009249113034639526300583020271815996558142923528095145804420291885987067347770320714090501822046401113111021387008281304997946556095505420021018539474154324015750897025356110829445144090525898689437929500951904385441046252144265275515258406631037902178593795145660253270925423486384549405066941878806614055492174112244521376498322026279263148947243883041080361219305742514615447667081438986430168793578514155769395748259356701191111525366200686780540902225206997428461754449570969551217224706372092447706425891060694713477719839651543197884449342470907327017000398779684749548679275655012677475233102569602495911811770743791895137616982066111592311369488480831238507885835133433223500649045975880340652122847636157812616802882417744630051638943987000663423325952855164249950276132540042616310228904951045808600655564822991083341651707583552700764044896716562926404436482198099069910225851915941698344524194442002132415824731413226195363958137423119750073388378985595390624137492284701512313924526961642248589835197191117025731119827314774463775824274957922086560083703915358417745878241304974207027902745324194899746450860460677479574439892193470479911716197581569745564048049488508161043279734268061130484279447331807505219274437525489311483152017970466259818524549454742724590701583334685813507032954434621485138448540319932771777866866848776950970973204410555779206917450362085078019835656119684549403735163356362497797573729681681528961193291154928318907565155870775197679450370454895043194794329238795079730622519414129089985395351920848270294386674861174375972392654339411796508184458036875635804994468689899868733581035802904555889686826874228665161806625476343039492202758368033386458306558702466276729629396004264239252023819999327609974232103904343604922514807070582726770381764976790680549351086320555277837723759771021540205505226416781884292064161355533275856943888899560516344466568255858077269076023159899243620043694407630641391052778492664334700777012347544826408272556997274141741303804644296442057837105492488991153615308716832161857952328757506379715798940012806372484558426941019164442505388053005853419914502741528671060815283219699189486814508341343748414758988193983636414242807369287642856054335445781721896140281825788254251303397472374607518931836592686369220)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4605885061461677979518054936097383659854911239858285638523447724620819435509965559212189069846259063601606678,4697654129345215359223825686687834540736721756030996361056485920080303246245461084793695865615078272304001048,250574081738822964200127396881602031747,5318316145172665756131082383519,1005714842826402077886203127082954130434451528340789757412054546920497160808149425999669180220674358227146,1034939118742665313881109993184794762987802258073281772358218909158989922455005694127316775127,2232717268081003732525522427174996219508641836792049599060046441230940669442543683088647565528,340171950530960314250746087843495702494917188188437802300791570327591022866658,340171951865479320583145954773057785816577864006117680945802700736817432473838,285803573664171828623017455461854556399,1077387221488946295517611542871643413216071082778360221348375864591935565924435471528965705093156840780018,10073614885225942982439588954598009147800774568073362759237584757904805981655703740164915043547299108840648947,204715715834702797636837746145348464884,8825951638127344100494658254536082242279695337289237678597171409006385502827874690073386630742580126371918073,3179183572912907672899575460094,690834965658227814759973550827109026166789133257472193539672630336675998586925657730240292964395612500543028760523007,4660955911744899092653821376671806230981945646613096171301640596643581553759289730179092014669682934047420686,1377628529330326676726787055228661432889616,117294695086869232311560892440361669062061644165399,45369081631765166707944624948335635514452718175805092564101212244053788952904530991514066109201768208106508378966996488925464,1408686131779297359790182240156643603947337414311682203877749366928318534415609613157017626233055084840055329844743628677558426513691,26043871829302538359198280382492957,69453621983526495984638192157509573897622171635171706171428164906399899814648135093497627310255354147,1210125705284387425220075670065645283680335158205564657082453986167811760844016408233016144166,47371563053654512611623,696967412583814226732186496665067318260011,8825951638127344080123303298231593748931229016402686328246920118744981920064224541524920697918841193469423919,8825951638127344080123303298231591938796235903066679130432465845484948005764319476049221762987670021171425584,41979616405791543288736986411746733285265873422154003693879438086727813868073499493641366854393234670970791218653528141705524,213350911039757357404988684168257974585,2941454345225658593522458636603,213350911039757357404988684168257974589,10005052861550576072360632763586792032583479489544934535487,117293223019939310667490138593108784160217434796357,312791306084547939653424341761739103392209206458033850455454027887004877942082352277523477906845752831946893752906056,562241829025340471414187230309083403583851614088752011039383128998410583452114596661990980983169759686985,8825951638127344080123303298231593748047630236132232623729106606233508213107829856875994250946335746428088661,1350377356543664645659304881434806639440215,612000591251862388160339384321847940110076191507806946506951205615349068151865802454502234931128456111131478089380185,4660951431708335020801022855136342976235356426743795189182347850500303083123871395583295513313715242255102312,51293521479921015841377351139418465746622399523329979126308485946009290875087872146872730923562578430901066767173764348532425218381280190310598935887093083320463730,204715716161567328730473668216618266996,23071386775420313126227475943065900519749292556710273449933731820497017652672259535227,5457415539281917798597461719516302355599649788075283125894595295493131786797814259640281768759742412644417357086963380604,37682752606190949247767363300605078164016918862698798099052006105214661228477014653278506142984499197518826192469301911466369,37682752606190949247767363300605078160535170533191110614194710211165326729348015006059090409366443785450687293854377798906261,70000501414317121797728250070960644436860420299062983742245716435149071254720742743770550213965623702,4697654129345215359223825686687829112982538756834335881166563637834622624214929882885002961123140126327812504,991021897111208430380705492526781038113180,34753174138137091370667459882612987244996317897815839157105053,39665940690084158440020446485368613021397116955539880737351930024271685637844221132139602923175381274207044101755222672650655,3169321147220955386635753927072,312791155741119942577373013846236481570774565285855200655156051464922218189966325009295434296543561454455638458479068,487098276598393030220158592224353774706763151546809310796081902055,38182514128554680490401979229276921664938653239732503282268144494615240571921392259357341878652011732869379633661,28198745605085426707492066100501183132789408778034800785421567586004314980221878073122779425029407186717445213408260550277010529374175141572091969046722989894568370088309797375]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17704990711833962829370915327729303358427734169385370643056594775068346842796603056078742326748489081047433757294818527256198190039006859544746528452270808820876256269434575252302990280807187670808623673397441748708593480616004979213088503022137301064776329302957174889405431623641589926488230446238939974608672323653034041308213241895191801621210342495157212173470885819115626332744198565666007939900259191939299329556091161318566434288001594087068903789577178229970792711682828567536041613169790133678073667499626756443605270761640697733010650865829067066505420384470417469542364320820607407432522252536084100464274534797547818062343744796300552684890528636791555258504105198064114947179387293745959388409491518019738390963796887503050475239151755733167147022096460087284630786018603983378233588867321113270782531117205247306662853624107906086015428985996441316342909612178289458107113647973157658690362331284027615896554395350732915687386382994927638571731138818202736907586220220030824600854198802788360056171165984312473651587180397478233100237330149673938789420204390132420208633656690573435767771085600665458470896337889909188000631417713250885642882031942343074266975276620490953614947798704698979196641879652351929742017757679775123586073497148898106076841938443605554230180783979418020976073334306152760976138918571897157473001139635157249010075453878387015350060063156020886944516746199660650525891877743978767286561240037391876567284301776820315577503523944854227503635198385204926069100113087414601700308094384476446762896001934566208534212318801322893593640965566064155788969930297440860275573129348757423725737276763210789389640285393232283603514368894775334251072051213442632024895727793988626345911492662434141006434592756249825556435900711967664666657207176546026698295602804374690317539442768324713186196515857498080484033396974160891136835864898382386640598771577446013179706913987089029679470346976238157953318024361574011222239949992994541186810989806125769109290531441914434884277435826095121202853047637471906299729846510633334130204065739346609207740247327241826124765929050595419637358071543278371413533316391824794296447969073602222455012472142341551427456727450026551806064552029112092005238441560031317723717104957619760398468690504640369230826864767342376745166290857134852964886728791253055063519363879263203055064208689141200130271714432783132578775268534116260586560144372248710883564743054786031506669565860972058514039087192994824095525818763602485310844108043244908717848288159487208406460255700687781562923980682921032573329308921366667232945954549338420700915041077129459418991975648649295205477061456737420945535176639428437378364254756781617716990286292890029919510458674054435999860148339677695750158910129695685706367553131429840161329994342279306380097109881169391708100711368978755800735284462656062106131457274255065320512997057479038769567285574842584717981987939664759946673523942112295141581187497080994042370395372083182846147464827101840247404994194982878888)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [487098276966239857821310607986902532709777533812202813837885420059,5602130808107540694159328988551375014202913048398615674158094014656338135512992925984349417266807569930530085260905239834909010308256771535278822264032051966603,1243916223342586608470255534353142675574404530613775531734304432535584704829860681125371606878927589190009787280610343828770309042641278790120078,126335341702689976618931196552399280461992463573097162343933041848353728522831649218605745,8807603649199423544698059498071794460438440022976211884301679314056529059734704234429755571937523656279831219,61332116847083385532699602247002225939209985290134917504737227123494638999167185332210690042702546190638099051195,2786688618749626894342111608278045323925865044589485208591090236033159834506474175,30506011848043778176200983613027008,20717288310320661967028547804391402315713012439991703933133452873686040261457053477191382174929870535427279209367788009210473815811928788,10939936195725623452555247528650303613113193026232180244993755391117250105889272965237154153373147194867989023739109396199179074209392805297277481750,231005979941005244626012649428552334325001281638956437705898858731364753060552019248454856648040131573342819484489654158233508748331591926651100290119724154979011045302541253456736,568963797782584064920872974657771579024233829374560908113543436396277523841637277497295025417269809361771,35537218114064400260445067332006764,162273198155342790985195819330258376966337536836387200683191183192710929182615598727074604554632663657292488527832912011101081229815409914744,65538393181150563008048395008390253179226052594251763286680692033377377182128289711597833400718466525885211194233,8478221260739914251321290069747170960610049284699367630282075873128310949232074204965667174724477,1034939118742665313882766708897057320940796472208485203451637438936268714710633058180626756479,8478221260740460641790330860377433875667541875415090302878925367897368716717003514282929916326785,355471974461750203181142512366020828585885791744917709058248848263,50623845237573856667326811632480870055612451199365478482228113,380176407276027287432251447875518033477405667638752150,69127888258815198368348548475975218100,249905249059177049409253694741084386229,38483182627596004389643719826482328616571054832853657258783360242532129812431153301415215196349455813479931950022,26444821314279186460970941052453883993601656706249455484287450926568148620939312482793006809261548997388916911194039916803048,38483182627596004389643719827393088051384041025937750204634966418110230705155506764731458811993081938033397314547,216635976206575095488273949113460225671996360922530483007969911847172282083244909693038519436698194106406238783349005817865155581,173312846941672109755113285892598271977544091867439603558633024441621221799576727655792876190903094656280222832733420872836166655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1529017304105436731069915655372529197506330924286753397931398314033579410327290708517375041019844977628407904945948588343485281676528295733378653843934988288397514454668554590551455077066164321164847357243507312662796643690984138019631294054411340768581711384291760986984487440994985152248709144685416875108625661209129505984423790159238658259178787501092212797286899846998839983579030475732989407473761385891653211254480518463327234686071528646925357263823189552738716963873851372645568788757925949971108929761755351813758953355825990947170014497558760172429679910116752887911837883721420821897103743277337562092599130267590201705300517705390555825196028814074202360069413529854790689710617748623766218338991397068097257430482741398984202678128246671966941332149851561082151287086508601555275259509473313850108960784673765348627612400411835790436236160767513214370253087862539287203207712337545454651616583602394387793759900765930588378412953773613302773257150180951007504175568904611270883976986700994492173498471545073090642919154275305712620617894449073012033402594665663434271169884888198430488949317252792308052531285623895583157273819074621847291914829543849237886321684705207861704528348932451389801802026050272920393241031359471357247228732224186114505999151206053576461220448006050294843782865523471136398006749115608160829854041943817154456517893580605942771105641524588315718313160957484101865234236315232359263378401250617008786776760730409414206963985272233592358426491252286213185005209106319737967444268006628645648871919333956581359898881747151635679272169584792664937274600799736855474204243799993263012586529225216312340250988402050377873961775817358484378309048106569515969387919610564835242824030501967386373555969525461260644459535823082645004399141293313935102399615484774111631341365554261580539513582609862462033772841563681896577724975965801693395951521011519124993550335245889933295271869939614348799120464121182340443717642464665463887447939924751728413344814783049213164992115775838373666513678359756346296217766460847970882300255138054913794969349037356454718062679527183849187171959394592739601611378135552482005555279638168696911047491610868971572258313333367297666066531329035956191459166504306086875401139260748784002599768640525369758116067238959601211438393197060043860789084940926935517861942180953510432516735619235186724878975179690359056955237941982353101208811869477675665363093210631531159430594781273445052429059941366663216282200510173856699155511497101719869665976797215915610737638196182046772907014157117104444055468205504918980176625378020805796632233502240703485945431812612665362404295948956368902660686360306703751742196397468725864724761142805890355046756825868130945454684645572015659398578492668939976074092942601685144366402912184745371210072204049502223856387009832198431088686708078586142247625697213624037179623555843013749150524)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [573444107586085859280252159002322390919022760421382248536248061487915538520358782921027141144978961576966,340171950517470464474960855105168535586850799398873869906006832957748167160840,2052663663998853135124851237197812475212959,7846757344909786867879121269079408124794341665681845630120,25513206811895525960373936260858262233400732017977303331321002,250569781907624042811965614090527257771,69453588567981377546824008251368824509317523740257216703687595292449300396853413980616732834606986436,1600756052656248611600903956609026345776325,1113223137363783009768542984848647117539832468727571449773837487863185454178428315634723935347603453097160,30505942510100884899528681235133641,12388433689084135810957675295019940665790119230924954635558371315923620301083740202547635565738735274657589006405989800782645026059525046229679584479,394058545146572388127013162581461484739463967915094066476656940400112181464482609656184560028407083359099285347087629,1021393056021646703878478280697713878311239814777625260945664478116516853894385735026954910226247476950293,69453588567981377546824008251368824509317523740257216703687595292449300396855831832255962092956398938,284701216440251446213998946518553788934438588760510217777628591454,41524896390615103466389492493266363545090864864316877375837995456270546275,4697654129892361845434430577972120590692840470698309296137586744135208138689135984862277885849177586091013502,48102813046637625124196885088247342774884326808548174849374812586312387381953701429697567702588675095336012854721,1419778842311542801685991447142010097632521269465734408565218683959502909476973265589608298328749741928940003774845920941506337813962,340174603066268696283151367966850207524466668227660254850737586454299049833936,119096887416867094437147361652923291261279161181995975469000275177969549112471504645141148759230567302006221000254441746225460724739579426290,831349565862714407449031019506624046843240324041759938845231842123606782705340788556278032968385253413109988605215265823739903478105016550208498618505213439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9064569270943609810399971132891273734538970120501230402782841799269685096872804572223892878648619247657433367059993782540122277339149415165667307902908876745446863838507976780799193896243833092561007609445226819477521360574721236605178597399299944366772776971264554596535154817272393196277677435488408071503431955265221785663623439263691052793258661877264969883865700606093053729242231871968668964073913931259026965933130232614904990056213746925440424033606654689037394448611476201755473365372181749712744528268611316795045475987046202862654933943266740682871519534910420639019604842905757394495620165799844763594503619492726891908833435097777470896359269209184219716063161661213429789514741973923418383567858082722403589258603803699864468914095229237815287809164350247262138275546798969561662706875876982592610650611292414952698132525131492033793780783756018300292203097766192032580973767849676689510428763512711980188808555131960759837323965855268716067383487520929064919756441584292404255109083029892471249774935716398494711438836968193579012009021376913998151884904701263736880801254662648386498081862130866783888118198295225710824750192658166548039532104163163467877926801456501001969982819911617772000926601999382352225337552584004305888374051412108689035245522342375616150678796133888954363716107072909757646150702019595878429313860589227348622804897514937931975825821447890782228447363095426089622308558052134107671877955877137506342692082947791589091397385364285355435438585583431426355261299413628378456280018949036837570910333056726997642985927978856663726440959216664819873261821028410967641842830117824380445765046552611065688467659742694803966155974773485653268585054963289868854709512077824360696813279103559488226785990856668279229221790813633302127022524265771588540466570483585387821100902709511360846378529899535807876152787616611142110689324998323709095655350664401088517160331079059020825557688334931409386685133558521448566795208354557449959828430035612569662053765307377015827813919393538107239884762703545435579061901538804534885410096569387361213340994399632438552789078941317273372703572153785797431329873182745752747791071213457123047395367021651871245316798830399409190226587724119712096462841268051106075349202807657599729038620500943905713832663250828279120065663314813907602020722370898971627754606019471562126401953938335250281566135479395999381110114743756524919180460650390566999530778125600789560875421949067420602277873399778669155912740517074023976782964130025138177660169936295429088590912298284477859459161122463591679391452171445599555415185923565805014324755926889206564970011673307228080052899229542103462627087909728758624951323037669670802950456276989362085800104244725104091228550093188176349552446605749200144677042457098439716978626255653920)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [216635645648317645275753337461718127881644661930920239914636229722024867103301190096872624239082437599421899713079578765505443374,312791155594304672812905607051097668060690001946603649384759409025244773961830963950332033111533552520110428492248783,8478221260739914251321290069747170960610049284699367273399364659722814989849089597596653328643797,16554942617142278038833872965157257407211144351385351280953148822747412974885357767399645460412118,568963797548903444864493190697113948067756980862272702748252004469442328363438350690358475015700061730534,573444107586085859280252136787429145600477361853939444955396864982048246066176506151926357522574326478569,5871925420732131973168565074248937781849411455189322553704320560723956666225625361272664798701374161373214468,14026033772472066589256198915149522030606229041810569745660155213585168332,1666420271406356000624438584533250641787245825573686813398316650669521668456172181771169937358,87498507212581216889151410375658267960289401044276247609691610936665845955503159566107459788422100988,87771913553179093379697973154047970630958546904366852946600706969048444270955395627426412893055334399]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11393319575172008394870362807611093737775143348533248674889880069887713038134858044863725053271979923840392537224132943278597553854874130299155403008137043546991622389099753129381058857473196639193506804235172167570342991311346286405708351519239978254727929350953151168652372823905210310499756012232382609845507135796875540958771831936082267124623659605859668282944574191070428384462222534778010048616930915015487256915659123640117780999670265689791818434863607303220493937856912441246658724045370106981897723804624381596849527797028600491928431357028337603484095202729662666115781315588344604592428340258766113005580176324424059984287646041158279383097231278752795442504864956331771234397618069922317565897189597501885590327213344638222745272776152948818821649832545064093109042002488847476430990440750924046986920470161635247951356854235871754379466946049980883607750010052297538530765063145497794087595065397283701285454961810888589680076371599446261975266709523656786531707783657753614244782173752487138883214170750865796116233916896445610544524612629785191599619493250171475803374908249973961084877515300092524907820128785460636123997746437541413580878254484552514343339771974812770294418914784449595028520437469410057320881678941903861290548980300323562962516611391418337407794697787234145242988520000287356573759733166155864739506845819339540628812504434180741270128903287496746675076439033816323316397602270463557956580897420774571130853308118555648320403605925086599639430525638931175269492275488088222830637103241588220543083199622096218183667144056668145554596638140434986758066098775649776964314565300346954877802319386643298671368378435352692108642501007526009954359547688744947796699133997064663120339170901803229961769159120215344482605284450758710463337474590293541169086330322417301482591395517930432453177193883298693209177563524131441225160615409891496116397788009341748429503536678361402923973537790218729354869219270870885131804569799780552059778440405681016708981091789643674197038292408701527765940624994228779986976646296164170843572998835730087318500832953823288790847719808334113974365103755150478011992625273371027145947841900803283516460079711490906312884392831090326522839419890390318474829530844939406427412101133793606616829202583511480210833664279876162153649293502881129703926140158090601247588725747795490364517419856796023370975713236829342802760926490004803874134465377237257238682330904347646099962310787755080221244909263673721195179263832577009962521036669821322847904949547851768024029227017478823200682596951120957923769285471761224812419689817220986386173745133596748675183814114388680146343920436335019811996053558003359377610081890764475004714926084821888488210980360548420179473863688096825291946592112)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [676059213334579885055368910789555170997294922423100823799067798683281768837153791643533392520167729650577309402511538,126335341643391761948485524501609369525463123391559232375016192762137174308357726711953587,568963797548903444864493109160485985356658214356619641903977015885196016244197866297868845540866240133358,69453588567984361607837154715905591996993018318208922292895001566884790349898976659991222135996660041,74707103424299607929728924771639687346615233891127497527590726862832154788273772991136339355122839949859547625809,11329475543556806145964526403144646955306891603,8478221260739914251295959114663267910624938787202423909862689596135685694693254313032138954488216,4697654129345215383669252595550113992575410266821900496473897587650654664957985042465768446078318856934373826,19879361723147722392111741106267827183302856108278933716242088974769830343,173312846941672109755113285892598505674460436847108693087432838690567389519145641327314470355594352553091186993860062028304071113,191800526540946031235216322088836049349744609797974652632305903260300027738585,74560943355702071446814119881031735591104187531768265216325195680731566900134400814051514529753559754333474634235,12412852767729290146300112975826457538528058058462502497553312050995201216584035582986494318781921553395980901777441600968328340899052638282052647423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 17512171278502571547443779128619253523164779133752517514395800078164861017311068553607688519371954134465941660033719281699989406918271131953338596526270054170345456629971815632399186557349073634846247682320508566190102497477723299801168881172542645741244738465243908357237096441218919324581203820984294028463955304475523108821176435578927867770038015126452642491909353152268637993294376011760576455446366119953230988923364767985744928481461401660907602522854166035410620815279876690468226650530599830151629974739333583125930061549834053002856374022397577506784971912821786373440767164995859363250510197560699624401539943114497491681372698086339017584649871842690112004719708067991202461652172302945295449964160246909843612209199919410493914668021152904206902672020251953570288821525179196020094577578792962592395139327243898360199274829632862825849774200625280677177140228839615826885037056455725310784356635362697549234669409175926994210164114934815113218602091742913228053140400245963080069987348574406751519750077798275533221691895681771383647983634383527440814893900747056312532867360707430478706705698541858774297110544106245634991995314509026896513046243093513473470560005672599109724718842385087370311052870865864553942342508587400510459033494413679463916829036173713921344956544451504333097917661069510449325135177549866592275904296700583608123919661296509084407742245835330331788628389739102779056432274172857708517298421699923830078810860701127723893372306351509499414491416155763792256476494119652053638889720974271424383545352665630491094716636218099740656618045754150664857626897707805015798329100903071322363854669580800038083550686978402514508065414029056524060135284446938641161710980203969827379384534548523394363871954795460843190730825712406520751179824421150329816143865622098726536325467210732613897023799977739509516790885124008011772246310825969114446834160343658953492721133755361619200922799782922671553355941852814310597481359839690622049249262834531144441785877142421030239863736772711768127713756633633182226768058072501480057615425109148983428626119576814360395687958929290264586342170681604549451622940699576467389233498651978032138766990395946937954595445513582117578487144049789352722814333041832331434896784983278872713600603436776532242225273997196610264890673417969139016854683684345617909266482965481753350919719557341718284768494409482507784651132212197898158460056665205639040223802272015663723147569079577941489707414661228748809214587542906086586501527708309847693684229436608466945970953656308141165558545657344769291294707599150172542499874091684212405282067875585717466636895498412993465953326339461479386697686215456684581804376764930451964916055322727050890875712293614314448230062007835926443306641617462959999646529952610067151389054855357577036193465480)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [271179956003210821818590253090073229854,140912285378089370295122160470866705104,1034939118742709779856162588535332560494438086721389369926315790539996618448239071891602651941,8478221260739914251321290953413346162623489776703569552049073328579057863225064598560791962172330,8478221260739914251321290069747170957998676874084427000479875406481990771208336413295482534738880,517862284365729539455973733229948532582819967833062342,4413967334101035939362797518354871182328790834936249695181,33103031854804450847416890883324880,1408686131779388153095625901465873505042985323191235398224509427242345337342093880409417744781648490146786605121572528921986612706267,64281984777551019766061314622883527590717791117116976373742576,44992625683362595220478436889721544922330787181670138609530856221071408626433803986124381883721831050857553840623856529119221436322504440717197349877887556644879359]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 572321701431091099736050907020487779054260294396438892605866181328275825872975331629038156984323636171694646318842592425862980437247873389252328017559266150564277068710045046810545819941697966791016360492052062019216694779875166022809117965851236802650703626708242961383790556318152429743225004234904059910543033166352940980039359544567543527209871452200366368824793377723211944546819468502710671738711003536128043180989939518127277206701480708027513814250749390603192978842938293700754801482742542989120234783141640605259591397435080505889743205249179722302360961681748738601452748741892806983333296959849688995188461415433160670063020922139176625183941659370811546000194404587956050108259633002310072156609040992793839355668209248062790236162208131977720648473534402118491476491484817648963923432352355536966404873509014088389222520772183774381118242768200569436316828720689477159921892861106655528093184518378751058027264096424926491922559655228857095996680328726291766244231739740997858087663327719056582762135735067069473259031636205448851731907816208837687062678928463089574005872104244379283813285665532943404836042993592519260079207779057394179772677623823760594105111595294417946665195540074296708814654983355810848719277934429880939984177903905389874160947710658755660870869765688246270258520518347729025945207109867811876909904222299939820185623837067118700655751555957844658753480741056767118495202797130939890399601329458516531391979405061593460318894817605081151449633956999934577421313828196952656868788907923566695684823979140725426569162597471675673517721337556385331616004735972043082404880544694956018749271875880562999568248813273013575701555851097728900457163753589231846348138265711502414233344958713867553258806664338871885981831998279863079114520262094507830186101939232316024316220869094848972360350251441796871575777532396119284322066036031218141544027938971385175712948210856419110245196768761991949049083139876673822310639321759938469601803452261032187180714010025059191467109771709024143311476670475907153864373946557371022757108243517121898138543398852049426885860723033199144263946033302471389330207446622669659101630939249003988596242614563741819085677954086383195814790529854576089539291439699512936615831582485202617182657821206464498904475653513303971494141725169538996330764844026015406833314461179665161172754308862527112296207314742174753924586199216633480883168731239128406021227083778241120801527786033345591251241497193532445454322796482230023249450347929217920625134461918624416024303438799686183727236122566891107335490128341221599693318534662229860320692958545884380334676426977103127122868670453636987268397261211945297811161988890491854950158583593801875230789502597767516502047296780441983572485048740731688714471287169509046236773278461984459457733069374792)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15421794634203095940977236877637862486151201430561289337301271955200056937790415420903,204715715884220399208198896354941779436,4437068485128946540528741957102,16020937709520821943876462473213694678096661891899122734073063468791341610564934294236731260648943,16020937709520821943876462473200214704763086572001789226529553653454523038353664007996179455524336,10293784030392232652842124658217474782787612487513111700264713015905611441122162412089683719989374450237816305,329669071140206931710287196826682015218,25962742186043669560208717403045363,271180767438244252285369801768826584565,24015393153007870083274670648606199,895967350459689665600523550968286852533937340969655863467404352666860935452134452484839196445128880406009,45287176132320011858895740365882616275349971370359826319083125954488901626548810846840848046024050993010065100794722475163134,24015403004543045903271312713072127]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 100648636157799339259198217006824236008500885692875913435608793539793371461266264244678528899223354381226095306794816697963102727574453197872561575728505779151095993986742375530409643586110244255397985473097981033037333096585709505789889845485950873442140255905587018540068492236959358632440135392965668973385027713054600631102734074724721372531751979490204025112395538044414851352343407798096265194703876321057719940750514753036006050339101627878146238341476571936852986426716284182895170657356861855484111907456651778237117724495006422111742912322679739608391588842925154006671635206724817805006697806702432479547144378103334320951773292795818770696957054935133630407320219321134079591948867095597151415183704530416823220402839473328690617309252387885627139385255001805624651334424728602821040910732657999160198750280300339949291601244915981165172702373409127705423513560769677861503071098248529160979884119164826640009278883543287769983508194241587106696885536155036276934320754435749667715319305294121055690902716126393815337264937859232008787420486402237239148760674178012222979327427807494971242348920340017344787119486256535021609930887057773647177581165374810089560191091508141183801018360752183763716274611137973728846003790178055205080497049611545439669263770570013444000434649441816948121648236256074340519284558650400672185390707188825502388995843295445785732359067476216448840304018513861948352855197864694734174244816394986464597733752746605984277065439201183164340183183441845064126050329764317301975892761989836682971289864225322119681218737705615058751924310684948046251987389312225807885606471477049841930450323649725837413799133851425670598972509416467115451423275988206158784515420258824269826544267374627441238629137308849539453150661592304817945284489057004275761818626569967353134322617439209974183774687140116265422295131737307702762898372494599121599239679495400580903347789236184168448031618035197365771654817333747386978794663908814388334889023602594374421012032894417865934004964415080739126040876039169106829566943843329568288768910547744032956200364672606418262610216052679402986483550682301708434740945107968510936667210545816627225718649927488411701542802274993051567432252636821618734232505890568486090605518606761087978370322888294454458705821794906818777368675629079245251381002753215600178717237016686417809214762238754798253554816192535212925280981511243971301258540264702861671368889897360643034486979524256854615037199208437709160662195857515343524781199996779147443196147991898842931054621546022708015444501516353038579956201571452950872524641291972126324330213820786357324598586630665752521262081309708724318234008125892334273520118303107910668765182866250914541787843529144771479463148186948172391450028423671802563846611103356440860951504226756)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1882543290307995109976948136520161551032175561061376522971844240392247163284995980]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 397 s23 15872 (Replay.Compact.unpack 397 15872 94109694923633236410203109669625886202213004797333162335544592885076836913491417284684940850138271127868760340941158424039600604808058445296343446949649585825376018839022841226680296314513229733801485019026191606684820895884360032374948997775758350373474983669310121950736035573547329862883552078576333653568593029941809257855467650544789131750635967379209493075915005682205305721376752771147364306339938703010789895004142089454688873295367741873306273966497329789966829214184888493193293569407833830581325616955461220283237286127158988474037149193807342388226143562084324797151995818366109327526864495335775544813135833902166464207118435863530755817417907170368034107871705751559877520225314036968865303384819159745089178825430212161204066533050124273555907829817070101954818969143957364143247317498812546561577666373092029496865592455480239565265394956142162190153098759372362223689450559162138745719313098408930366169348892078266959211576446744101130955851858699901221007876668650582676121714935880675471462088633850604743890837814598077454554974994266872225549699309467149918251154595733685640562021704523456621167927110174065877872002373717468570198324881152495104192704785378575606297176970079918990629568252037333780025646582601868458649234672054336034140853275973215923654919877101630018618818128812522393995414228092206418381559881113326196156382607579284038372098909823333269240955321886825490320841130720252999633940267341179324476637378409603304969170162647660958678637641908550265699476900427884039376983900066806785149019531486372228664142171652816314831911454192295612008051334561817715530399743214280924923537543222364555804953364002855890322221200349186267456958576724938006623230627093819292123078033409334230904304328871685227661058383556060030716037409451541820833699378879244816559823612216502735482153215475104105226653322939626838645056832847603656427846367585268125634344380463516205353445025972069860966198404207575963935549017155641441599194878019007993744376422310188956314231620424634376592716666935449316426808704828851487233479810010019357244940322913371403815952231992119441099976697529585487700442870490498934095741087268047116561721817458093946914874749751492716901568271420612611356985111748743642195662486983159763319238143235295135703038303704415565121071460683857532010316904861705662200884372094025116317000927049065881770245624414020459183118759966213964788622041803970542694720595685438598287910967477235806980536162569582579504981774007515320530334610153536244532930030)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403044916048043613716328128346930025331631778449583409201160 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16268
  rw [show get s24 16268 = 32570059061724203403044916048043613716328128346930025331631778449583409201160 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403044916048043613716328128346930025331631778449583409201160)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403044916048043613716328128346930025331631778449583409201160 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403044916048043613716328128346930025331631778449583409201160 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b56,b61,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b56 b61 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
