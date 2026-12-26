import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4227341) (leaf 4292877)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79720028971023)) (.fork (leaf 79716807745549) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4325655))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775696) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 31338833174537) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 98414008639539)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 34638307680295) (.fork (leaf 100609542250547) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 35738356228151) (leaf 4210999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 35738356260897)))) (.fork (.fork (leaf 70922862583865) (leaf 70922862583841)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (.fork (leaf 52232641437767) (leaf 57730333745223)))) (.fork (.fork (leaf 57729796874309) (leaf 57730333810761)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 44535523123217) (.fork (leaf 831958574674898568059919368208) (leaf 4342097)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033618231379) (leaf 46734814781461)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 52232641470487)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 52232909905947)))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 52232909938767) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 886434585716887172541300916262) (leaf 4391271))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4334095) (.fork (leaf 67627683438643) (leaf 68727329415253)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 926053502972490749277473783862)))) (.fork (.fork (leaf 926053502972490749277473914934) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 137997233135739) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841345)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 96216999387271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 79724190736401) (leaf 88520417992841)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473237) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)))) (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4555175)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 105015105872015) (.fork (leaf 131404458745999) (leaf 105015105675311))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 4571573) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4473271)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 1124119076801860423673539772486)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 128106595131529) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 123709085556881)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))) (.fork (.fork (leaf 121510330671189) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136904298930389)))) (.fork (.fork (leaf 141303956119769) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579551)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212065) (leaf 123710025179345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 133606032564323)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4473317) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4424169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773485231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 136905775554793)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641107641)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204713140347)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956250849) (leaf 141303956250817)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 13690830915)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 131955757547606) (leaf 136353804124246)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (leaf 22482649104)) (.fork (leaf 28925100048) (.fork (leaf 29461970960) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34293809168)))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3121299)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552)))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 29327818776)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩,⟨(endpointC h 11 0 62 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640)))) (.fork (.fork (leaf 22080192552) (leaf 22482845736)) (.fork (leaf 22885498920) (.fork (leaf 26912030760) (leaf 29327949864)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 31072780328) (leaf 31609651240)))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 18859016238))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23019765806)))) (.fork (.fork (leaf 26912079918) (leaf 29462216750)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 62 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220)))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 22080307254)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 62 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 19933003852)))) (.fork (.fork (leaf 20201439308) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 22080487500))))) (.fork (.fork (.fork (leaf 22483140684) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 21 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294300748) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 26912342094) (leaf 29462478926)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 32281329776)))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34294595696) (.fork (leaf 18322751608) (leaf 18859622520))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 20336017528)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 62 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4227341) (leaf 4292877)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79720028971023)) (.fork (leaf 79716807745549) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4342037)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 4325655))))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775696) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 31338833174537) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 96211495673895)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 98414008639539)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 4374835) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 34638307680295) (.fork (leaf 100609542250547) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 35738356228151) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 35738356260897)))) (.fork (.fork (leaf 70922862583865) (leaf 70922862583841)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4399639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 44535523123271) (.fork (leaf 52232641437767) (leaf 57730333745223)))) (.fork (.fork (leaf 57729796874309) (leaf 57730333810761)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))))) (.fork (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 44535523123217) (.fork (leaf 831958574674898568059919368208) (leaf 4342097)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 50033618231379) (leaf 46734814781461)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507540) (leaf 52232641470487)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 52232909905947)))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 52232909938767) (.fork (leaf 4366867) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 886434585716887172541300916262) (leaf 4391271))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 67627415068771) (.fork (leaf 68726792478765) (leaf 68726792429613)))) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4334095) (.fork (leaf 67627683438643) (leaf 68727329415253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 926053502972490749277473783862)))) (.fork (.fork (leaf 926053502972490749277473914934) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 137997233135739) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841345)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 79724190736401) (leaf 88520417992841)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1000319630567095617528907464724)) (.fork (leaf 4473237) (.fork (leaf 1005271995260933923337441165334) (leaf 4407703)))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030024147065341137164166103072)))) (.fork (.fork (leaf 141302345244833) (leaf 4424097)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4555175)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4571563) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 105015105872015) (.fork (leaf 131404458745999) (leaf 105015105675311))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 4571573) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)))))) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (leaf 4473271)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 106115557073053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 106115691405495)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691372719)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 141304358510783)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 1124119076801860423673539772486))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 128106595131529) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) (.fork (.fork (.fork (.fork (leaf 123709890896077) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 123709085556881))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353681)) (.fork (leaf 1153833264669796396540917596242) (leaf 4473299))) (.fork (.fork (leaf 121510330671189) (leaf 123709890961621)) (.fork (leaf 136905641107669) (.fork (leaf 135804653068375) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136904298930389)))) (.fork (.fork (leaf 141303956119769) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (leaf 123709890863261) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579551)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212065) (leaf 123710025179345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 133606032564323)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4473317) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296)) (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 141303956250857) (leaf 4424169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 130307900334283)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773485263) (leaf 140203773485231)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310421687)))) (.fork (.fork (leaf 140204310192311) (leaf 136905775554793)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641107641)))))) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204713140347)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956250849) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))))) (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 131955220676686)))) (.fork (.fork (leaf 136353267253326) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 131955757547606) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 136355548954736) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3793035) (leaf 3940491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (leaf 22482649104)) (.fork (leaf 28925100048) (.fork (leaf 29461970960) (leaf 30133059600))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34293809168)))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475)))))) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 3121299)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552)))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 29327818776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462036504) (leaf 30133125144)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3596451) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 20335362088) (leaf 21543321640)))) (.fork (.fork (leaf 22080192552) (leaf 22482845736)) (.fork (leaf 22885498920) (.fork (leaf 26912030760) (leaf 29327949864))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462167592) (leaf 30133256232)) (.fork (leaf 30938562600) (.fork (leaf 31072780328) (leaf 31609651240)))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 18859016238))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23019765806)))) (.fork (.fork (leaf 26912079918) (leaf 29462216750)) (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 32280789038)))))) (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 19932807220)))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20738129974) (.fork (leaf 21543436342) (leaf 22080307254))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34294202432) (.fork (leaf 2236483) (leaf 2236611)))))) (.fork (.fork (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2482243) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137027)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 19933003852)))) (.fork (.fork (leaf 20201439308) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 21543616588) (leaf 22080487500))))) (.fork (.fork (.fork (leaf 22483140684) (leaf 25570148428)) (.fork (leaf 26912325708) (.fork (leaf 28925591628) (leaf 29328244812)))) (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564)))))) (.fork (.fork (.fork (.fork (leaf 34294300748) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 26912342094) (leaf 29462478926)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33354842196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29328539760)))))) (.fork (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 32281329776)))) (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 34294595696) (.fork (leaf 18322751608) (leaf 18859622520))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 20336017528)) (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,1862084285640941804983915515910,2416681423240792168138723168270,20771693305280312827445610525757462,2535586541190792238241093783576,186104251986539797038821883895200616474,43974660955555465882030788471492635,204715715923834479875035254791665913886,22717804197570936019325552790081568,2795589178279578608743152335584827031729545696354209435684,43567507215594198805125342282715174,38944762041267400733681391961641001,42512821916204311943080085215842346,180786690887057399296261342489443831852,170160738001215903420886266135027650606,170160738001215899141187540654882164783,206045106109574001498458168018311352368,180786690887057399296261375476134842418,4536095224758256227553485590579,32886730854116157514563312765433374896712696565815,4496476306026850073976747790392,2177945403340812686520137377560824216293433,180781498580256658232740009300354928706,43567269502090665129625028923592772,1050917575134551064595189440742090894774345,252573765581478272060221599536183152715,186104251986542214742670987781759832149,196739373710084838569004015051107209302,4753999269073820604872522731607,22717804196366732980586532435136601,3169205089899514502266808701018,145237708891,297766625527204496884829708158133866588,147387617373,42269670743487100654289191162679391,139865002081,20122051957483014270628282619662435,133428187237,129667797095,139864215656,101030090274871637800221066389944143979,232140323415797669238149229,1393966071032206892330924618769496099524719,2341300881777161219535163002824500014649456,24795162546915093287026,70159795564498742596180424894032399385158027612284,212692057929625910616795628322530791550,39674790119581311752153971198857352,329669314667782341886561352488838500489,3169281252668872079474821173388,24795072277005084692695,25962752021863400093065534578921691,25962752094399687139706233443356892,2525698731155825208326818042082,36348613611995264012430942070116581,1644360053834124851057981014944967000494409,947461101360763281642352238234189933482321,2341312181351267162220056653913155284963666,196739374185455023761037313553412002132,5517633525046295649590906427186056754282122195994022416725,24016036828635119678110564402598231,11374343845905590849790048658827259712239997316,334986226650931676194581820187061522821,3169205088866370713557492830598,20528264704622118660652832067817868,165508114913033589042080036710906237333,230704401396626166712342468392023115040197929150792790066438230904063324852650,15482488220220634526907103818839648241290630773016902273465226158735468020459282633205,126832543507458131755611230991042941472120623738280367188542135619539883693357312403313151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 57413478655751146062541322143865046067187966389571883144010943440328770238397925815664852173913131458544115355207287579845082111050957632759886494843505415004963476737580132974188415385925384832299877404992204347297508487874868009734992521851095923034500942847613989338104177780935625278659478257586746203884596896173002085281201574403853181275110930613407369379509347013895738720066160070615351353057099786053258778708981608860232416578862490023880189241105760259051032300462230498842181944755462165543538994121621851144280536870085106832486570898065236343681683126410420214331840913915484546004430612161998931770466956062102746648423286127420115176281843382997796393787461996614326724016689416669808073239144739618119664616263789928479598853879977261802282225354674334313978851122715652498847882210513845916370436861621305999266486590600827252755177481094467102189351791144416540125605303833932235325930201362155258174248172058278905800261059019665896012086110238219971692121990171082073565863737738152737969407069645880823764791855369841927140010975672900988884460101829004190538979105394243777494146220806807061636523351869444566784652280642617413945960641369702984495305116750158442158417453458037208843384291306813365595396381409801150692882578351948107800318672630596055252500942773733527580098182152518452392889152175104573638437990772830714419307944283703869934865989536841760953459608883941382496359509801081106427677869870590070724322704700729651424020266101326769197875247513508955049677767495822014169875209961265159997444969429103535510959983459575770737155564235027386113125029339200377758712489799424435950687563494493965052854270666976873592917103434127036918115316521884311259873809633210704931843371783241416900386391169186130729519007293851074052381344848200229985487770770161478358179584619013868522724304055428458623889059177575912277302756978934763389506020166750404516948963401724558218136549865816139226427263405792260125038201696840542728878832933294454282482363414493288619477046576243712311303723309722968197901850578412721460603241692836553345250786554655964367478262836406926268872506878554744715703864523833717724154102930214295516330174671631138185218575926496679282118700385865492124166033397630370516443439010756979171447053428798271176275203421192248570677634417465972515673725220207526075710533072428918663113271468525119618616030966570980858099217693721524426579717813423314320160419111366543550233710082278274750459246194755553978483790087641543632636062163371677242246144523574248074361841853222021696089954775495877600266368743776526716841432619991679388471467045061343767582956392472258730953316769016132818621359201200789710529968501194422537771894539107837541821947943204098061974119059559018157236241927377776786726488802896173697877710785933361912959943376260671517933718733913012257314550347234489437931651004924964321141975148950133801571970931423530377691463306389378767676061820432335757794685911410131583957086854164051012453033807912788292856686038297667508936082080031257438144075560938318705106346739378083991731919414591755062569054634872793056270167666532471033447266796874013300295498276966369094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862476172014914599720371987679810136,2341300876828104719811334990829858818789987,43162096766047774152942870219264612,24989711368122979023220606944547430,43242750948432238402841872903017067,285804709538530755002259443106014761673,204715715329584574506237204186199102161,285803329829594543882776625237187826386,69726694506885316142734592112146083868913660554574032395981682068958251180651339057859985812231721686,32454242362093741088905258800255708,2911758290802637286683556647645,2341300877963929563555027474510490168103646,22717804197572706780649241734025951,148459852512,37321971159045143031472553543996130,36348465030176330186136438178845412,149533594346,34887794776707811614253449079100142,3961659608259324773984574608113,42594189297145527381072347183256307,44616326149135379526446868886957109898472016268132122969341349663989994230,329669314529129430118844100839923421944,258732558061622304208327418,11106996269626630678731362891016902063950140158,44542568424457712653901311507501824,111667484381026326074902016743526929160,41945152189828673927506035142103828,291384330431801868715561749,17841908446492996245775707139115049466559206168,24016036850396227171037260188619546,204715715923870748239973569215937516316,32453915510860388584745727925981981,3268289863133308068728265839390,40242826342711010456606833787802400,11280364530980378038400388012060403033425221266563219854120,305741587804222453912633502745214980906,3941850149484205748954369037099,110351135219799594749021265703000970814507220112173,291120890849837897745372305292482319150,291121621541477460303176515840265360176,4476666848432088471460024292145,24502874109260193320881697697502003,24502874146735860711267074377716532,5556157812406466560071081202486,1644360053834124834132871930343378427253559,200734117808355358642840545602935657273,291384330431801868715561786,904041075565377960457624274094220849208906528489476924,329669314667782341886543331485206188862,1481004570367263352856031381048371540398912,29775706427637671673137684370494273,220046931581730594809975618,24503517952928574582014416839185219,180786690877146625427060612515202601796,493049167114208026240671047814927360173263169951105367904833190079533069800262,32453915510862602248077773164024648,41864280006663542030578308029223757,42513317113980395484144620070376270,42837340469862738669863241236419408,43486615319706200879726026239841106,495763044205707624570910992776068483013574185216706318624507977204718533776214,499381546994373755677897586057589980133988872237507586250741026704965819077463,45110475893359959425771834543510362,45434994447018386152554990564086619,138791064412,138791326557,138792375134,138790015840,138790277985,138791981922,138792112995,138793423716,41944676733798531495709248820712293,41944914447302065171209562179834726,139867362151,42269195287456958222492404841288553,145238496106,145237447531,145240331116,145236661101,145236923246,145237971823,145238627184,145238758257,489430664325502400412911806064237250679446447039870983664052313992301779522418,489430664325541895133684454533405863052848482930304100278600140579285784499059,146312369012,146312434549,44218049870799285927118155486925686,140937827193,140938351482,140939400059,42593713841115384949275560861864828,142011306878,142012093311,42918232394773811676058716882441088,143085310849,143087145858,143086883715,143085048708,143085179783,143085573000,43242988661935772078342186262139785,144159773578,144159052683,144159904652,144158790541,144159576974,147385979791,147384931216,147385389969,147385914258,147383948179,147384341396,147385455509,147385521046,147386373015,147387093913,148457952154,148461097883,148457886620,500286172691500793733871585908801742040690508102274786542751462493043635426205,44867086978116139380684467528078238,149531693983,149534315424,149531628449,149533397922,149533660067,150607008676,150606615461,150605435814,150605370279,507523178268833055947844772471844736281519882143877321795217561493538206028712,507523178268872550668617420941013348654921918034310438409765388080522211005353,42269848960903835281478738002482090,42594367514562262008261894023058347,42918886068220688735045050043634604,43243404621879115461828206064210861,41945350216704183943947613135672238,42594387324021037397513925176824751,43243424431337890851080237217977264,42270086674409139736314939791774641,43162037289307330768059620097659826,135590018323750283076860014856335922099,43487764142570948211683791339721652,45110416416619516040888584421905333,44542588233916488025066368329192374,25963197756440607443559670334100407,44837182032233079302155846552869678870254386402796367334263704603617301432,37159692081219635016118158491751353,3453613975693117857172755692618785148154199198668012846820175238903006198268072890,30830976061325863755319075576124347,24016036840724377838219262232368060,37322020676646271670718814619046845,32291636424574613711617968346076094,3169281252668908119266956415935,3169281252668872081673844429760,4437086614293784211702045217729,4437010451524426632295009489858,4437086614293820249297304687555,3763492480381300689683561190340,3624840776211147409582807520197,2674044787859293618926168249286,4753999269073784576075503768519,3941811461496542637806823085000,3941850147122770305940413682633,3307908780684068547398021354442,3307889435804919377075756274635,3307908778618033211142551573452,3307908780684086572792720856013,2753282622960706511864854680526,2852329916837526664636671726543,2733473164185317259833700914128,4357848779192263241168394654673,3248480404358026903089242706898,3248480404358026903088705835987,3327718239459457803828832244692,3704068939906147500669728920533,3882421773158038008253802222550,3882421773158038008253802288087,5051104882929962842485103203288,4575714142308998702820923479001,3704068939906147500674023887834,215350837716757361802056450171237143515,4753999269073820613670764811228,4753999269073820613670763238365,4575714142308998702820921643998,4575714142308998702819847902175,4753999269073820613668615754720,4120096588261364548656664417249,280485769175762097949789580204547707874,3882421773158037992859834127331,4714380351523042100809141457892,4833217761362263787724288037861,4833208089955706870690890388454,4437086614293820240499064181735,4437086614293820249297305211880,4437086614293820249295157203945,3169281252668908119269104423914,3307908780684086572791647114219,3307908780684086572792722691052,3248480404358026903089244673005,3248461060364195340917863093230,3248480403177309174984658392047,3248480404357900795702069695472,4496476307207441694694159094769,280485769175771769356346497237945357298,36348613611995264012428742509990899,36348613544294680262278551577203700,329669314667782337311174340452933964789,4437085405367964597072870511606,305740695368295163999969028906449015799,28162158418041220318971021523426910497602312031749954675812209508647441400,4753981135186490356633856152569,40891863459700451058748290502497274,40891863459698679883016460899718139,116933601584033242607104381085009596091044570010620,126831632718373310563681802958438223344718457307482805713822316006805825211866842983207934,23933897005755848159244089678730239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1158069440352433635578221775833346792564025344343837485124053990055414606806603744832912467373921406449432564295369478446137211358915177134350468586636036706107340470707376095448611894490234113382593827983199937669400139385997681687985559530907957759718286995327956138299531445837349458506866422543640410089140119201845745555576481286459778687220976716582697368307306867022864254837919859647364755059481025145882502425820009355747072693008317090911808976789189473464009621535056902629255053920463081182712324745108129033702287586646526422225521821780372392901277134882166815794968425307781371011433693988870234965863227819723441291990500035301132383036967223851388523679627611484119952390190688686217792952178280113647043402248739430146392142745942352738707174963434825199825927406511556870832353984017695366595171890154496517339953391527965807318515678025973440282287369583038628688647518226162276143177279767753362233339196429440780365664876099126055246149603065307940452643122536441266099208288526168644900760704775544701888879213676145850880619912427048025898670668101545093436613439255200681721020631871744965723807557355511977991502490942477187412139575695643702075623991899907234495186444539635690507251260027867554358368588619446786192760808843719571398730354211209350803437828224737453568386600360177159454790271371689052811393541835757176065734493422803630026252109184628201762533626969631369019567605786071747030214753449547842971600457729328015582811722071520134300099710429889378978502582538721850360855080163974285575613181831204979121600193688707250810037180083924181897785427897158836447846366323733496742789278830322176631280830599552399199172217271452207189319554881521471076426337783697794203610821367275881856523471833036985193824168428580062748324350062958730665775341998420816468803115320446549172648536433890003150414305928493723018461071352721274315864720077673867823918467860589979591915948440070574449941364894781269070527652979727448526122383174352665531931250112350509182259299838733911724454015545360982271041771959532322404386350063769341900797409834853575926200539040274746973970520969777999745242590528378744933935142993401583748090581922835871268860454489018067129544536559114699798003570215538610672087017478796362815767873251478412757475027189476633011266579894899250603478427753107206249692134633648393716166000650414918647822583376581855201274372481610870802813457077719684180141515548156888013767669775147738598917533452510146859802944975212318733752552106546195777728747683322724282240567463239489729779745182632382384404034959939113553913592899646773548667422005741353024491012098626649716487393109564602428601378393302112589950501122564182387736432551252826912801601781841658497913595504987401724583410451234221414127723413510991141596441942147661328693673679210407572421088567156547619763254497529809052943668313128540357846949425220066991524241123606577278985753094715385682114821055940361465727263846369020206500676466026104615536291584564894676054169332341762176978994924703590195198586389172595681772710457549081265790069838541007570877760733573501200112294478165683551039634518581874516826411936065894976601522646474986682971960786780420470767904997902817557464102336280936476020641337827312449065256930321484156584250790401916601784857182859783189192021209443027073303864805049351991959871368335294195467433764420551667511088435729049703798279103945329334850012617104891645179749564339526294893383888116252430154319096013468918291814385245697123069239483871054129060410955400490184977375086837238829919528123485439423635050332516465678526244354466394994216681537782149419755862927555414378272586585700157186601116467246613156059542178093134118165373006889375683338382178422248066087347986876765334061337316842881240768688007869012170214707089242204508219686557727256027114952709500848653651016976219260584)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4549711394572603867728902718383357571207631872,26611551472501989515868194491077634,35374939035030261663501614721930244,354244615838900883189965544579389297670,5620457541502900817219817707998975871757128712,196739374185475575647508677245140505612,34238985495089327314007140776121357,285803330275256584802972368094839116816,886073374391403111043590286459438851384822646024967187,36347989610424589072672802137445396,59303795131343256102683243438141650581883735514267013359347858575783466013,305740289611161948329642283204863235103,69726994880062242520714928910417094827431509349664705098246185485194631492100233127763267934123103266,495763044556198447164373607052621967091359745503006888818718143972123023414308,305740289611161949215212099532488086566,3479275619725248328983523385117586881175983144,329669314667782341886561352488838501417,38944762012251852933385782236812330,329669314529127008725412001644814013483,163707363415856724000925370810305104239307542402094,38944762012252443301271329315492911,1341079759840499971006083916684386130050996685400183856,2700651025758472939899007879572004011414577,3961659608259324773984574411826,19959772941321579438559091086857267,36348613544293942338457013966607413,36348613619248818930129712503493688,297767842590622960051455434777733534777,37240900967143111301280301044536379,25962752094399687139712835882325052,41378641290187205579067107781088319,175397146440018657051985400766827420561547909272644,41378641290188386404907991969535046,41378651200962255605644567039120455,41378641290188386404914592797889608,93181836446898737465609506441047436784487570871374,38944762048524497642419495325668432,1388501613280369568504978614305522044048468,41378651200962698327502338215842903,41378651200962255317304222540076121,334986226650931676194744017943636218971,38944762048524497642430492320994397,2945653665003042088581688901435088437089374,119642852593410636267825210153010730084,957917871879315610108922816183922747620137345190204525,34238985495089327314007143192040558,10544832519685995402349798394182754131959970044217669391471,26611551471292768548348385963545712,1785942772101373367659424761330149093545073,1785944106197622846978523086358806916240498,204715715923870747649659740058528388211,51428270575840641747968444748437024790786487292403975247893628,90986729141574786338816573450770883391011580286077,11106822023784523077279157907352514671982417024,37159860451945310204367207345001602,499381546994378696008366178832749063900988983604665444998164654835438133351556,334986145461851586930250754379193521286,829430722490882611886499883763293505882429414782748005968207811719,6154876281482826839552003768441090460240063201800580568202,25962752021863400093087530986476683,196739373710076376088194644050213835916,751327671079381300143742187551609514912241527158019213,36348613619248819002193903611188367,1481023850745019875295676635358312045745296,180786690887019922300633359198328099986,196739373710084838716505899046529111188,36348613619248819020188510105638038,571203541923962552343289692933875604245412914877503807752380856851210158028437844790155780834466310034583,6277865080990853758301752222299267939262545565646878151835,24016036887872780005138174390310046,168821191800840131848027118312841203506587338118305,196739374185455023465907422772567741602,196739374185465903798283954435140097187,111667484381026327403067590050614645925,122967220894819198996242782470170776742,1007347473570517371980573178296597484410025,36348603708474949747400941826479274,41378641290187205579067108586394796,38944762048520955777469957113124013,38944762048520955777467757552997550,41378641290188386170687825192129711,36348613544294680244259755021210800,2901980534962489597410538748409165874566321,36348613544294532688325962169226419,329669314529129426429441249515931178165,36348613611995264138558121526695097,1611692281589702242575153509708159496950970,14274088619341188512830270403691151051837150399,36348613619257083251618719209002177,886073374391403111043590286479992213703827217709569222,24016036887872780095223363494253767,24016036850396079687169859078362317,170160494374556929970088086564466595101,6253255329904748363783430613358150969577077830643559961894,334986226591506925170187438473491518759,172635677713466310401472964143709314991759016834745673372855408871435890494290393924093969056259590094139675650855106408054527322,36348613619257083251634114519373287,8511596051213531618809717201815522085741649628971660386972614729692226293102902851991071438771694,51428270620735048909667416174157964887254394426038249168049657,4679299416534793344857675346952150948170111759472389977135130198926146285858836401833576422280010137047832061,96426974110771256276434337853506724824706944569593602948863487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 162125772646982216308057238701898457383289127889588432276443515405463884125557066024632879473049194037185611007301247421451594456487598808539514365354720554890457622387226578951014191000053587560172388813910321097902038157928079813616646446917690959394354048258974761925417589303779817058996418505908060694283632200248675063990069174229963746362296503582615791100756976677105397591354646507532153237379613775099052357236732249861787456057898372986592532442605227202680144554738308263786913691481030908720549936798991481505516931936504108808742332823127977839704253115878737637676554862491035067315243812285232570464781649319879100380957760077087213419086282131500493205081457617103068540340793298681798781064586076274048424088630455000976902598134591604249970341712304013382161313318402510136881060117128268604766262705184301692977174724949921374500930589539537306715521107586452716071296973900439967011131459920415336582079526634185012727586228235048206778046945258319254589468181754231811159727725405093430230927160727078407203489706951786718857067939367463628799530476329124406164174653044348624996141144993297347433668576294367021240818644756144773054100790163850662552136340552557884807258010237397472885218765245792830719778668906192866808209401794068632240080209052795065690148011005367078316579244186070305669343304551639414504980576425038158743911785752355782199423460099355804191790441923738329864538518481970042715308123445246618217470096651620655613417001297977178739228782588184586331179902643749354109566884663591865271553570681318615628452311311102578412697107330100671036943733085302077789019950419939243988642951837476407805733142493006605375056130067361096072631349402187840654852472295486519062541622749873643636847954042090067700878729029128520662125748007424086684735199762687767562012676155156413603409046815049183222606020359933621146896096128991487731292600709928853048827072673231145570242787319678770810989811136669571545524011081666552362857429503075903735534879902336814709136071516446799061129099980984869066578530762871751491580899391281922888154350838191207905945891467379947385390346875060965473927793848203494648409698792083210853540579989122997977824612455758840572657195373636731683916762281547217905877745803525126759201745677499400985707025965270201952885881729842800901430807910574900751371870304495301011083401076873658500508844305294958817887904635395569751833163342497001124641911812485358096998084727597661589931688302350095652633970377540540550869763731280124973569117346814444647991881784355185645484196557347816347776392753713299386551802951455266175987087561253391318889954672329174949673822551305738038011429691302497893579500068701380505272901973162434747539523324923249051492479675342774828902030983086268626915792605836132041371683852774556343368746398153113456599751546384895549871214189881819795569109159225917317520620884812693121442445373823314868994209103702709314571957067187616500518892941359707046915209264697939403456410077031546226490072162769915640486888259401722225916637668913344105019538492025702557622378425601046373865122241342835949943797556408952792329404713915746916282490515356931903282498421)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [180786690877146625427060645501893613068,180786690877146625427060665297129739817,334986226591506925170187436274468263492,40242836246231619401088478442165845,658266107708774298641124767214276116486371948271640319607868528224,24016036887874255834744861137049185,265862475864986437616253205729169938019,416155983205561675615222120723771293852102620409317302969735599678774114129514,196739374185465904093431864012539434647,286540952280900012872570521,36348613611995263976402144514283305,36348613619257083251623117523523371,126832664776050021639913433315240864767173782528510173044552356657489295961797616732313450,763336832263763222016784759420263486921912837445785510,169496772792779882516213845453894850475,113561278380,1414231471828655482244782716973697589152904646750363568246481111428010667680528192751019793506426972887786627959815237862385418082247,2572451126245655053523720997510208826252956108988562661728431933338170350498945299618897636747206344279325243514797955040,4679299420635988574143063866707574543183711011559305064334753474193499532069847645144542898769604573223458794,429102029690206727738248034941434574402621487619789006555820686678866249578031638813989436320642782333505001399699121893851216694226172730251597582837061631]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 341765993898607217911384045661901621406941698877605193048727974323339750194329315976921081500541393881442582500607666413272453578102724223386233385190069309522892500587741082393206421557882548249234681568001813016756645404468368347715633805425106367446938108899627470414667708039745822715151804443599237253474668251453059419468567430800434666004193742250332700660615810660350843455071485624548876199126421660895850877037856819342088492988460451859973445204698036750216802471152333017916941075817023748406998431912288320882146469325287737235024447774155102298395873036522334946383600209423522096060035343151090836388938459411011768039261670439542420027971108654383983999957772241314000483951518964064151566544408435635271971812540498942729382262168531691058306579615252265300537438000091429378594048969392320190098034842947081090119775401689882849283282087400983632393140453462517893073979095140804869199972220410952671158308878572591101631797509759792191667090946584986262712392350640064593942946994327018142879617488839789483093108091457639550720922701136959124121457326329261084344456837760310535851565109330420128850430962270657803605909616009711235597952134271090088031374486103603426899917537029710999284730986778704091696716251899965145006524998229607668230220004505450494118887519646097220015348164785490597080446920449219272553988314584249185719870505688592124577803632246346558112517290423453500071571824738307941617779532542196149868005546206739149913897099922292770473143873135172661575872164172899939383303727267562358858502604341078395390674461159266537668899826976676916960085603947453200609616161701288903465303557243554071554211410771583864809518840584906362083352558440603456896789862298059368255607723174745991134674938513795844114249625771553232238501298179293835603381612463280066268697067487760439950988388773695045521506363836310447192213224049512342324584678667518896926173318504054037993346976985437442847844915254549106214986948348394430391260526447433533884181151322962760793853895501052580855611457824392874213717305439480445761959921515718798113524541745381632703351801758798805086201757776188916443341155812602257989523757185065559113755269022304482019134874768386957687399725298152281380371926831476751700063427632015285122539654725231889950264336314941928713425995590296318825266498315665764664663130330980170397618543460529627443245024775391180219701070514638066827620936024136232238367253611246396134894964390185932571483081466438047641864182469043206789060919153071963923673806700569593830822315422290976107768149633288502742181908869570802601498075350563960387786306006712153559555009651899657188523369491553270131402676907695032428583818456666883739441682942416855516494800566347319703642024363317026270166871279606025497848998734950929382133321526535432860961634146246829540584)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [200727545010072261828227523482348886072,3248480403915305045320213469248,334986226650931673833344533357150345292,329669314529122175530854708355058374910,15482503024420168657215995277739363373437552518411708363180061726442978027384850192704,329669314667782341886561350289278376257,38944762012251852897356984680978754,329669314529127008725411999445253888324,334986226591503298392206174830169168198,38944762012252443247225932884711751,3248480404358008888690196355401,88431287059663199562113333663126607758584455469386,181454388682749623236625799429826550094,2814859607345103689718300023759741516880207,397739251164516792961964370,2814859607507293618933214021940750292457811,26611551472501694385977413647636821,13630809339457348391521168549583192,138253991962742876746046859520825104733,126831632733201031691114195015422525002092677607204148786088633640173123953650232848718174,19148843016445345784024781799430497,86177519970,41378651200962255605622572242147683,41378651200962255605637963526412644,41378651200962698327495732555651429,34888101768912445249870633092192614,10794867515916378994874088363897275330103155047,50420746497902202079889737350110888934293412654479100730481000,354245183993966258135752028319805184362,289791500535351403848500148974770362732,2814898825899734948486219871193763530479981,34888101785837554388561591849425262,135574231407,34239015205649089571513020943800689,289791500535351403996074101564446775667,66088858179353675268031404005543874539000007140844163016268153,180791640716103037802978328794078910843,3971604240612295381216374364541,34238985495088146722386423364819326,14274088619341188819839400146465459226819959168,269408099157023010857464874322448136472502234062625154,362234832558000212017263669949102102916,3836087548218650282393803440915119821295819142,28867913632688955832885666729829324611443595778440,3307889435804919377075757357450,25962128096455789640779783964760460,285803329829580036330057194135986018702,4437085413632196007489959270799,186104251956814728543199351196382140818,25962752096817538851017280993008020,200727545634048443732645679314963470742,334986226591506925170187458264700819864,8511596058673683855232752232631602938293573455055954761569197133199270638386929293206949438331290,206045106109543777319787973784808135068,627198254804636720204980289181162482529738991372103986771872150873435027093298018264279089016138641807775,196739374185451395950524763940745124256,26611551471292030570492455897831842,3169205089899388377286107470244,31804799165710647363615147497200038,329669314667782341886561420658827860391,904032306555553959089378854991524403604803207920097708,2700651025758472939898859693068292361460142,196739373700178900403081743590612310447,25962752021863695313034909334673840,2901971893925831704530549098773975979366833,44045678570476938492506955148963558228436429793008314336750104400749601417911907560913992030112436332452019893482107070159285,354244615769565360657607717522465986999,7405904491031576252048251611940966137172410672213540477370,627198254804636720204980289181162482529738991372103986771872195474925424154544301335715670341658672732603,196739780467530425495439910442933426621,196739374185465904240951760211743480255,627198254804636720204980289181162482529738991372103986771872195474925424884711041021808801738868444469696,4437078158896686718790319643077,196739373710084838716505899048676596167,627198254804636720204980289181162482529738991372103986771872195474925424884711057947508146106627688339915,1377018814961397298710094143134070100016189727008233932,27098388727737259745465289083918798,1611692281590009245660119557938603012364752,196739373710076375793046743273470859730,92410168387665774227122023504932788791712350715015085452302803,4437085412451604391172205091284,329669314667782341886993695853505944022,196739373878445893723133114597585918423,196739373799214103545912165580394437081,25963197680277837977869680838187483,186104251956814728986137381747525163484,4502492117196319724708155407150028152873006467807169146933475044071902,329669314667782341887047811617607129567,627198254804636720204980289181162482529738991372103986771872195474925424073414662921108952617072648624610,32453885800303577860326058170489318,421583737267226300924408653884129046405541894368653911965353422704457178061287,24989711416483701102559725712349673,2700651025758472939898860269590617316039146,36348613611995264102518327780743659,196739374185455022285189681470086093293,42090562382721712225642074349339304401990629927487699842131370195527850529183344814359046541381587904631226341874,196739373710084838273784041277499873779,196739373710084839454447730584065382900,329669314667782337606862684192157211125,354245183993957794326849152608494524919,180789044280397931634582743388680100345,627198254804636720204980289181162482529738991372103986771872150873435027012247623728960322511860400232956,289791906767859638938543304787067804158,196739373680365814259847758723611367935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 57376840789380448444401562054871088844362242557585661451518882367375100958201147375974251136088430260218306705514878748010680049241330229846492816551145541352979246628239882421168227230206897920798063740098357016387940023015112098978340433932562664036061621835663450687870532939742292175033592343486947217101487901270105402196017730111799432032077962946234358056410627866667403530596774854127269104171305159562705157344088577659865354325369502045836739945302227244297246413911576975110156015257194656007284773114081749404513154712105703618963669657819031586402903977604608695471565511876764184633012749263140502056894727810165101527854503458790967628082867103477433193362374669989429855776361808338837171999694392451190937131310354623981216832914518353323749940179471789857007637644499380436380191750434056691548118933877334753743543051465130501205058856556407973245144347018132225626322834350875571298532061117452056367453308365236410930695722178884998415602810010616859913824448503186600571032779966390969472289102352371563332917833972599550914656403636852791761863946976121885542785812298238060422206705614504783600042667457514333081627829772221042035514986648864749225854764888677960326380937608383061485554240269571924398642769346634846768951554957801820547042711316317673294269276016559251274576979294212981821921737580093817485620028850617735268316257302134673184646840768076873592285806531112926771201159188266981601304651362165334012495409976895391817161733536334919741828499076701423349702262940035749500958651496203740232153363478358032334656322040676357675676395166384863581317662114926005549014000943284152641756149735881525901453104393258368710039489215478608823213736984664896891696709606994584435581855616815807886906946739336019728237245752349368017986669556364502981745883927509084031879090825249185569819832018610003761618408776174217881404322197224242763668982718368379993735703362796979560460748519313413289753031717278058128247026957303320647744311665758501818483109453929392539521369809650191433543258391699858246120861551397517836435536137372254271083233547779006711678726388308876869513572623455853376497302825447086361831758509851897453572901140949194281684008636349403107042375896002366738253312579810279900496513691552492040761627164291103429824571021775204439888754614395753607307085642008404399061256215385932627977610168173375262039642986228422200356198304641926739777365683395661239052819403802704311814925181244444840187437858192161006425337080635964263297966468886327922003075527999807372329023756013499484978199407130278882635012114916954095324454301320797254419442220098033057563063489566430028412105714743417761056274136082163449114388591206099483354098652036845792400146812510745624369660428260304863762782268118579838383308875460720737094716908894156934249017751839996845676164222537612925319630895904816118743379560060611220286714231451524831118699052874307616664727365011124314357803994092543624428591270193844352679951830297423716957243456545664388987573831433570692310165094683321775276479210924762007395044364653040222092594476884189239085551689131202259366315985722886254744630675710678034187507531072413621)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [196739373680365814850197616675891976704,4437085413632196022885269641729,41378651200962255605622568215616002,196739373700171646552944082047056747011,206045106109574001941288112178397485572,37321971167507476194809173950994950,2504641069548526305335372002714241869421064,348267877318712142683245419468543040010,11280538133259982205459231384879482356524236259778277808651,3307908780684068547398826662413,1039013190027549266857549076241240020098596442421065977587773120384545568523181515659720169999,627198254804636720204980289181162482529738991372103986771872150873435027093397069183457574428309842926098,354245183993957793293813470082250152469,507523178268872551673002753429620499673888832553647773976546887672566679771671,359053624936848659371366938,41468604950067456088607,25962128092829455029901055595911713,2703702151933648721566110947874,40242836246227044608562604036069923,196739374185455022285189657278682405412,25962752021862366931282220647488039,196739373700178900107861774218004011562,196739374185451395507730837582561974827,76562286963456630884397007956684873355681029220227537447738288778131620205983465302570352262051371565,1611692281590009244450013146703256426388015,24016036887872484803189796556544560,206045106109574001498440136028421134897,204715715834672573900997489475398572594,816250613611354318488446597952844399556456466489254114783501228596,22068687851210498055109441380162147,4437085413632196011888273791609,181246185890695916327689641719604732126376664406659,285803330275256584802972368088396667561,364510647879031654425806763000677767001389578881732869378363967992036797367757205408686706298692881090545138465348269,35537218121318102841946314344471215,19898851687610199213848124329629690725074571776568289993014588229981061311845511033711728126498849216252365401292399117068958305773263537,196739374185475575499934724654927223499,22124778550444591446594293426587290517248580302,269412849394183482057630422354510742272736904391793360,36348613544294975410161736666749651,2901971893276794588750624522022908462209748,26286993318060046896767398479764181,180786690877146625427060645504041392860,126832664776050025063516650278996382749605225214863529745117981495856783161428420946139974,2901971893439053865579837921443282954591047,329669314529122176121204561909292473160,334986226591490001536878406972133350217,40891873363221060489669272447753035,196739374185475575204822857070028823373,196739373710075166867227124246249708367,285803329681024809187524107456795089744,5051103673118321141768980503378,147921341859509855069545695861062099988862982332440617001745698909000964001631164328329292968164236116,957917871879315610108922875606253559101967573994183509,180786690877146625574670626888589122391,329669314667782341886867665433489054552,227315350190566762419493051415436925786,957909102869360940312429130533429382574964507863980893,196739374185475576975818374537202408286,329669314529127012267511116365095770976,2896650335486922270927977336381814061734753,2700651025758472944737219338763801766402916,5051103672675887553964964518759,7405832655303098032839588059269133716424428897701885909866,329669233399483760924209034749625670508,13070008007874876047265256033473607220590652797292856318829,4753998062509238274873430645614,2525822059446141796254522311335577134486967935522488556400,116933333969643018812124374462030559290551485864819,65041908008317137881781279712488734027491754711925,40242766921589419978316412020595575,12163171760102820245245635681879368058920333613897967115128,265862475835275876673440246468148992890,26611551471292030678585444024490875,319035490701512684686790588708388576125,196739374185475576975728293747220061061,38483200975587119394058455427243717765323384698995252593870791561909055636336838401979986883955491202959507823506,354244615838900884223001227105633672083,26445224822837368985389668530313343145403462702001447927051899368602022414896490500083283686631240580895959795126544342555544,126832664776050025063247042582190741801063068768723742324734416045262820469371761351302044,18724891117356381246606741446471167215927826477227323270279649391971444423076539488631648082729889,41378651200962255371417799433362338,627198254804636720204980289181162482529738991372103986771872061670454233701081161966421916303603613670310,571203541990708072147943914638768986762846865960281447329778258694920341508876729633512000621965041834994,1039013190209667062998429324210175143006460157027439175209058121026727671993353570994746399736,8342165824471025656843581889804407786701684328444329111350996897476279512033983208094244538078683598974611681806637411831230589672028696279154531324,12849152066982633288349186841755526664210913345508426783743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51914931196246916261034772969288199765325826642241506358819031165979086156695787265438308761440509203950739940332824366423153496422032602885770895113060712802675089976964932325460903754587302072533478412476544975984447407873680335652073067708479205475173275595584367561021345028348912712657475359079605515599155690835568251750117832920172105131745663556368295651822661101987922542148629433598740969530948000140597934889178343159197129503268014400925480565272222957892513954100809890665143060337549377775419619496279022671343283528031315759824482682721284580914320916365033950523863719909100668832125690479746301611724082488524051317875599841628731531684251197492068203815693626171522414659024831078940733888394378842589290272374053469212079998172583846895918250009643335110370240499669144833263660824909149334672633603427054908775271610897719209887725787959153822557930294583142828877801029358199307908421071806086944033234405653378021921147587471026463275207117622091266286426792596506804216346868566025635673295738124597328442731580704922130232831057940550911371997290976021320463351923490063060801370130326067447193389503389544013317398454180618654099800903420998644172441231895774594327799202860520070666826026774347263061634542211781671136766097066044592195277284422904588973418603815864758663160848147505329065287651028167417493386392021528358692183381459937967391768975565030555302636781356241957247565152680917426145931705968135838147999060771751796487206021142240841923995137019148499445333616121740990137478091940789818363423892839718140396648225689987055160748841410940962182332692946298170564528781610047662743136921739020502128598216771845678076789712044482534758923414367632265795348654121356359776064989790954295802927771966910138645305556168058287626104011532353526920229304824757354817287911115605515069923568636416013750815862474519822437823379247335063989156171942101975081217103486410505291280189919790320384340541357406368689990687909980792596134394349609134341592082592128791099618367308558090276837351755504957843404755340082027993982075704798805112889998089424286142787408502261422405007644586001190410154396798231715992341599252438553554070467407544024832061009761448854682882280143521545000516429448074656099093427566281151876078467052538161899536094365716619184713811616846170473648052957850261443528320468731975279681932673222467407812689250198267305810943410386408003620967309079561567232254626218954859939564396489976562199897141844447574173928383863999526206681233207382061882533471303969038522845671217336715660546309157146345309224902779176179462642860760661460716038230573598489120496766551606076190731160741336575520097562367257629972682742572945169907589834999995905652175863669695840132126968477440839307054939887243901460442589122872706749867618570810515522883996232344658834632741492481375835126778443452161124365457981456619957449054210201383357341257884047019017093601510713067156918214451878345668761270715359638428038701595897570207859571201857467440654093964757366981570514135300767055776442234288875479203040583779464292988189233026083248235890754239295173857682423997007489490330394138903798615520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [124973288054790075676879760345791534380006599236684,3383679019506195164679838232448158383390542095068301686511282872753284,4753999269073820598275452968232,15482503024420169075103398752708830786262581636807097451749806646150030426960658799941,351586728002387962581041538487933836615,334986226591506929155026502343768939848,37484418617267437644061476641086795,25962128094038380849515685307489612,25962128094038233131441306458692942,297767842768886324823232579614715321688,5449923915134233737498270170733166880831954655847162092463489107888640344248554890030669427896397245272137059,850780496270947030184693008998123726528879874283497432058440031589,23059444264832962988433279576468724973077372263,108524258173145935311373692187889221404084943297911,200727545010051708318298544116743773560,4090933632977909818035484708516204432290277833725559535970866167111266619499126138,81210194753620531223688575189309818757056514260875613875143067650306382554145098006820286278588800391,627198254804636720204980289181162482529738991372103986771872061670454232889755057586087231918414376312201,186104251669590875664896802942441725323,1030352308396678145750697526672746093356980280113855321396959144249628905883730965947358536578494709734801,4536115777825355249546074103186,37159692092101738334143883918810515,484814970777868088527396244,21905774902143333542426947486850453,32291636405231357677767748917239190,23853123972658047252902510973787543,36835133924361464071286379633548696,36835133924360283479665662222245273,36672854840491326993900825301065114,4437086614293694133112160034204,196739780467530425347865957849767320989,24016036828635119642072964848131486,36672854840491326993900826643242399,5159836853209985630387390553504,627198254804636720204980289181162482529738991372103986771872195474925424154544301335715670346059403599265,627198254804636720204980289181162482529738991372103986771872195474925424154544301335715634312861653769634,627198254804636720204980289181162482529738991372103986771872195474925424154544295290348666476767398174115,627198254804636720204980289181162482529738991372103986771871660240695806476864912077189281197085432061348,627198254804636720204980289181162482529738991372103986771872195474925423911155386091895625254291657301413,627198254804636720204980289181162482529738991372103986771872150922437683151209748018369476601925112798630,5199430377267353556949168987559,5239044458524485725745940962728,5199432795414176724581936766377,5308429557937433653837638606250,5437327665273008792122359422379,5159845313771883211573554453932,5278660957928441062175480716717,5120204632899912386988392816046,5159816296010221388152397012399,5278658539781617894542712937904,4753998063689829893392087129521,40891863459698680045194426265116082,5051103673118555368540612795827,4753998063689829904389082455476,196739374185465904093413845215983443381,22068687852418981315028874801880502,15482377042627079063856713258718569946544516309470504075353577725587560102148405894583,181454388682749623089015818043131174328,25962752021863695313028312264908217,24502874146737336648951355551456698,24016036828634381700241429459344827,196739374185475576975674250551691615676,13247584645229733836846057142770467518093041085,40242826342711010330503845198175678,35374988619123491063346348387081663,627198254804636720204980289181162482529738991372103986771872061670454232970884696000693913614203381456320,22124778550444591377269651226605962137548791233,180786690877146625427060645501893746114,14274088619341188819839401179447089757147405763,38944752137747086576750978258148804,1377018814961397311337922372282001047773227418799971781,1377018815095212671564847581162046185396555404418620870,44495928696170856253150239624106172729661813828336531906538570311527929366181299488365076452477158320852070145479,116933333969643018812124374463653944861820362956232,110356576607101801813367781867384436560106065501641,163706025371154781616953599482190788302644208737738,32887310717063413337113088666322112093838343511501,116932263533857536659232071598319016421005533421006,2285681196533510132657742840354781131353221267549265185317635629491750059135961756012093382095,904032306555553959086863776766251526758219632680902097,3228176858256514768724324771766765520679133630615411123907702559643801564318419250498447715623512211998268091970726501842,48552154674371923910100,43829788191502278696405,330041766593454182076882390,26773830569670458128924066040618455,45516044799233774060102301738180056,1039013190027549266857549197595557827789780848896241504669233666189298424087423913773587930585,36175689439178211602841282442540258445528613887450,984800728847886252752229897879882612347094704056278491,168090530201500326967235255770181145508164921728476,883690587417443010141411715751191153053456997543196120488156962269,137186287070,4753999269073820613670762749408,1030352308396678145750697615606495841888740684319286560357165111549244312095648842394747671510931971612129,5449923915134967991215875672050391604120130406618754737292171540233468823597637473215517794248148171731607022,5138008103359584011919198528972083056883621817320275859635176660356609500374791385404897359004666314063191535,135576198640,2889322887977256424447743070174914533664088033988739995042988205476741018311096972602100104637170585549607526296568626112066396200447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4080373141440635404060225496830707465645808568831059246614823487217834156543945504244277872318874871139096511969116968275069500439443889833316643418772693402344315595327716134123208477351831485428010761701900736354607786760861908155988427384343362757125105049606538371287074444145521079933031912456398464747365195501782499660945905572072630001535377812780648793625110818856878354167204074176457358791387711862355408546717557816578997758536828170151989848917932148995846540255308029169430861959236406889481174524734199545982522169318691036274808870303970115225925069043689395461729375433833966210762552790058012298127559166239121932867365998718750979560581335988940478296024646268688944130912589658811626160002936444128765762255595323637563811827254395549975979902252389764499906540931227477638201376765761623192814643720518776660936591766554701484270862801033096081941811503864691044768899949042351739908758693538137615789830010018819309532551180721447974995103055258029040066015866091997689202057192813435947263090599834009167063912399182699768640289960099075653899861943560832781051466669631169557824454718839987231135714516393163265214800524675042805216970562595053602287420760917483865870684525242468845442746769362006498805982047968807747116877709775454811266755494473491330396375824548882256449874129560420377947046757701805059943350345186845961723213506230893965799686011232358790043008492017645909334285816304107520715481908659447535914801012099233045667305688161989259813412735999589141402918140117793987819614556723409439871227471812332143395318034258799884805216476437737853057517383002728438550614680055077524402956523301351946582536529139343004393931694764898833597473094717081690749559981996353640089971974859555537574446697230834722208675120684882828993978505900804120288740359821407342557164484779187922617185376763947917645683635525036222272708793255006534181093593777307233693128305358374333940156592530650430092417219493569606364455059157279365563233902784736210538175557458630586456780997844572371254918861355778061303504525578103931854625206339848424806625227853595863005244393591589338590433208940131051852655856982068453837054531681089629300885074644490263797675970993528083755335349691822273131687663922751386653095135823450298060441259753479598838454533313362597085249262890729465881478080567177556057761737653523808508601944140760276960414107600393597677553961088277305849777148312257143085067877826391003998289341805870603832464030721949041128190771579019165750829854946422120577968065492189848882500483447735730238617659470433353298413757056828970446746057084503881110938487852781064657948188377724679470015024728931543732099939554055951408601892039844256662598228300867008761470947322337867800144562061747640698486800698052275430133997970956204697400348169848499815216777522310873495484340058957753082435000413336298236514712121154567641110690372992357893754419817065591679865179047240721203711930959351951067456115029356618343774016279471910546488960976561373399971926839918193717344780843873937767859107183315514822207104211139911998261279818501158974036905706043706845718106027562607695318389435883995362016267654592323022209)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2996127357592296109132324126680414130100629436062629749603308384204142952487966335516772167310421998748881924250654580226,137186811395,2024940591562695913615492220179929375636623643960550810363997088768995360840439906677989809672,37159692092102476203906832300875273,108524213413721982187621044777635611778373124202001,37159741609704047619117828265844253,5449923915134233737498270170733166880831954655847162092463489107977892327698735205169493464158042068619468327,21905774932368840270103697900543528,627198254804636720204980289181162482529738991372103986771872061670454233701051441731416143084561442643497,2373971973440353332822661843203198518173228,24989711405600417246976269611572783,36348613582981044467807019990556214,1252389994361004062564640208081472282795577,388070205934956382462778940,36835133924361464071286388491918909,26611551472500956498200064340237886,5279133646005376947520297606721,81345683059,200727545010089186199406317931283914418,2901971893439123215611988925883110001843901,43242770778445114142980012639428286,36348465030176330114072247071153855,1039013189845401777274170845718453164074601924450948832552313370109559184473499830001344814784,25962128096456822658439113727319746,24990355211792098100055484337364677,126832664879801548590748746539036116310465657245730352418004039313654102071725676824731334,2703749302401941072917420941108,68036222405069095051132,1878274002845172221561146838146761905672986091553333123176456002125904907970885199471904399233,289786876145961771415217476801295687554,126048834611672275673324870845773236929017538862871523315925687643369253503860837482877325887162916744,126832664776050021639913433315241208082094993068334031452139096138871504387731087163498377,212690516020814649356227553649929002892,291121134763639718960558638954847084430,82955771791,1039013189845401813462401385350527954287002701261764468928382213383567927023899231298426871696,188919648859553344067230642898641148626064440926104,42090562382721712225642074349339304401990629927487699842131370191508185699736275695027308880112297590200849244057,1075147476780135139603916577391985812117826139493564584402762866219498473945462286871139979250378762985370,126832664776050025615845077648911540222948363302634703355922159280445491581798084121829275,1039013190695334286055414189975107340510761768982574795933124189082915957689487878977524703132,126832664776050026941142135912702691249189490950345708010576904803694953607889356752789405,126832664776050026940522048909625900117025827199628145841361626989829163156473316825472926,126832664776050026941061256072701239329805489905084649118555993370427331890446045922041759,126832664776050026941007336179366938050216155874910609857208719081582250745483838701543328,126832664776050025615386750325435844837749905038112743011638084705822946747557653898174369,126832664879810595068791974537438829109938984702092360659380626747552379040525899081555874,1039013190695334286055413731647783864815376570524310273972779905008341335144653638547301048227,125775428271074399183126646861475794294005523570602235473047785495031923250158793663621477426868101028,1030352308396678145750697615606498381798817562076851697991554621241599159626886049690132628906149201158053,1039013189845401818891260252172641246367023711470447865814005632579751241057479827966342045606,1039013190331083868762869079374717600638874472465500474757108246086802833412533162519166033831,126832664776050021639913436606853096130604775711152768486335082914917627076341045737398184,1030352308396678145750697615606499044366466853970975291728117399836042594933347378047241924508474685890473,1039013189966833451469440194754401861509333589543611476171239197857806131902482262746202218410,1039013189966833451471207365346770385781139030031782525819375371401983096074066768057843425195,135618089923703613646759004219776384495484713648480661004709137890494876556745074660703134193331314604,895967623866030263477014075294460980186064179401915040642205820915548098121536703890168263589032336924589,15353445833871386619033109773157108838283251299587243126251038147139324019331627425750281070157742,125775428271081361829890247630258153545528568320411627767012279364911011735870434151769983869675216815,1030352308396678145750697563731643066048811304211174007835934681571089464726374688370244288963392607199152,566463966442589067256083270287512086688044764211372361696776749360902087733967137613496907293782768300136968413618097,125775428271074399183126646860813132284900294419769217575716386482889259058824957662322191238747496370,150928811606079036313417813262071502799503650728583132463474326105787918528260604209878339601203044275,135618089923703613646840523665372246507560912145171222742408020529003885092198975160499474539279916980,135618089923703613646796059503105157536668395747396267705323038010961121814443896614201219221762973621,1110983392654980002994917569866733198047821055324698712763396285972860761471859035406232830707496625741750,135618089923703613646759004223310119073191617168115637125725648078218687049332385742907129920181346231,8511596055689562289316113882666702976165062402150056563786942835806022867221945321558752559734712,4991224191936219435176105991672749493777001956631609438232269754016674538374129294124122584602521977657335737,69149497586994179975320632209829503335532847007765242906030255844265253470614693724877541387939592060793253896122,1030352308396714813393039563045713885213443857549470345696944825280365589218544018108615784146959308267451,895967623865973225472055525123250979576019610889282285691413762774480211529515534899321007077961983172540,135618089923703613646796059503105575415841736582313085044056886815236563190182445993074676327721836477,1030352308396678145750697615605593756101651029300105049671174246961495487871685732783574366531087379832766,135618089923703613646759004223310105593218283592795739792218104568403350230760174472620889368376221631,69149497586994180075453172662527501392144563267216635790676236203308015806884813653341508559106171189944335310784,81210194753627493870800511131031351834156982343479286035107825667195255761779985879339958573419569089,1075147203240254600321609776440477904267196556310064359248701858212759551318057628916405031843336865030082,131243555083042871076645254084091368372604932381962857729751067781459856624057103624125989301625397187,131243588474137588948081533509767505061393462801106995441171477299366658366251285931604186834162261956,306407824127449465148897195689801195477,15386820631307650839047007964356556521510374327267019880860006804843180422507202238300092278874094,567679797543520749622428237101252116136999242843888847643558703081004282494929743685154324884738164193305397089640437,2750800434315868722811875104308857713720067786773754955960442701744033953325721215490063486791521769421211071547183858414399237758975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5602052281435038134299022131253326956606338253762532356489489443883194127707364656710814076845236500399849108077055602953678935686467570386436617690371365116643435527352130418972262526289350938279888148815732568632681108381536370373453294631727794229240830038675741150933261765749864788150491880571063385864033701943041612081764182451612733277794077658264190960405611966404139170565131206288181020899103139688965734570908194248865342537171147432952963499191557789100328274256844519702431245836008614106917321970992783004050765382889414258513182730538608863871250104636267450173599844337201542929035149496289283082177788404882473825484840913411530908815135878190809886783237298610924824818381050823613117880384110440902366140739654326376402249179441902597718801828181720745713948907995234707632800689460019621863341764048385056172857323979073618627729730135884256161617727988975737744432492633390921114756612318482806272884226891281379649044982201820693325458778081521666983459082460713758234766220169649693424087280708671797958309237278942831477818226184517044661792409011212769806170992614677617758677139966855842666659149568921092839785344341388143194782343561826084278354727767732164370451511977523463796174698657271144549744971591889261880299487872170463241213498678029054789551543463897050037129038499019603663387527160984038678439305170511089391248416105898246046239064142713663425545998688566604071440431558015809253780189078296949167090283901986094695268509809667789006191427288855667650326935345574202045978080713993685818995123034748364986544921767816011083709223163626061041831153585349602448255645977488774943298434936908051107098967033965614642302966708894028913925178192382466479621546916396594116677316888452060544632004172032188204438166478433463834457921580555346617570974499231022790363034145520681772754352623269229874478364655368223207842452046217377603422883587456082515370802267522558766040024573471347844435573168265564329683419800640989369034896770408427529077719438290205953518979506947127700376841985326880014017563244455190464392235455545905627130578434385754120830669533010534055186343637960091659717699071815693867449231399684203890062203168661043463670017371025757427288259128842720855562509806306206330232408671883821604773997524537843983902026528766228497135004834722234725003039209785296064765200933935714241707573219281360544614478477383615429128692712550088765780383281385367528916045390446797611604628266169948195773803607715413219876282998505955728577147426254091852544881990132444833231818675824606315737947479149831053318828796295142797371424009747320161431190256554138287545075897106918521955941866898750275840659864277857750748363988486321553991038897356461160005084583826491201561800721317795548374438166514548726030516051583409156576276213408892395259477694087369929532536060958352420253951401959602480544320331794637435912111589902911296286082316888163583535986144859127667054457045001420644382862273364360004271963997611337768565045522529842221057217774525169254904744375738806653421521629413306473007763552730087870255313516637652162331595792235038987306655551236781374530665342563559583911697)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [329668746621658110020739245842059763764,329669314667792014031492556575431205005,507523178268872550668617420942109430265091492251526625511068910567105293099151,38944762048520955777494148786430096,229281494487936062202288432390962146649683723070095709449228597578217176281515911165354239,4437010450491282843585693622532,329669233399488596627505512079257248005,9809162813379557668365207738423880430771185112591521816838,196739374185455022727983607828269146377,36348603698803543262541502466760970,343610791872621557239770770623390916875,2700650360008570969491268022784478535917837,7258716076169727321545649778172901950622073161659141169429,7871783135089207699740047655433101289544234066405268496665,64284780483442625395964152784056235250158006090193306229416222,78915710080615417238949130106996108991241332294370155414821692625133223213533336088538109174785470853741589668138,135618056532604915793123354302617233011926417210894011071793652909531203491440363290933491274942095660,1287202231928277182200142455520274339261030427176411439,2814859607345034342104000622520375800078640,1110983392654980002994553319449437450540387497962670266948373614612758000718875287994509464758681379905842,38944762048520955777467745472913715,3941850151993125098955074543926,2700651024622628262516547352407702521684283,25962752021863252519119547878777149,297766625527204496146905902017716166974,297766625527204497327623638917856633151,12176773166749205293149606638955310836053287232,1211811276565921344399533435013721666240762738039697584287989393657815542845739399531400185630408915296578,44616326149135379526446868886957109898472421916324196002749828609015718211,1075147476780135128662683937341548872770789329948904297030468009835636502968844529316756614166044410487108,180786690877116401986188154424785019205,42090562382721712225642074349339304401990629927487699842131370191508185748736936531642447618838241060375471694150,329669314667782341738987399898625220935,41378641290187648300942468996112712,284706037646679130557169941247393951603822378652652605578267435355,5138008103359584011919198528972083056883621817320275859635176659955179741949108790756930111958578287945556377,34238985495091836323404952289517999,229281494487936062202288432390962146649683723070095709448417073409474004442739168946266585,571203541823825910959723495408309499316241583326142462978025103881831571856134254768312629887972482851290,571203541823825914441289788632960706177478330260926095515307882905265798655404149551056151488305865794012,229281494487936062202288432390962146691590090357322673939232024296403944177686071971258853,1530005232583052626827539876662878144668136,3179077174009660196687355945449,13070501880338518999573702751218117539862747442581048762864,37403289010288591981283816769069556,1878274002845275973088097457780412363400645967281118257281894109246897832159288319949035119098,229281494487936062202288432390962146649683723070095709448417073409472971100792074415481341,23728580941042172525214396591429588856156103167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2772499752986075436157313955546640909043065647979554609582861698986454979958913606251717705125313814882676753208214352144622257756045252967152082268080634790170123845166357486520238555574711696579857840592867474509651021062791171944198395667330594808553106292395762261619728038081515587348131086452341275565048927649588710326405645182249384855389393878252566645627095754285950249844537091926532728576092103816060235910858839417680338428270080337442687614756766405580362846447934601231158251908248597218934777774461399227171912092758368812379777783526344154029014832863308914131369608492299394433619292372244641423208098607024646650491987977369179167107536313849834623219812258722146746090076756128102903872314723632038649399814984984222037386924893709302461874559313570415462690572370911231259893546191348853047675227578696077761236425418144711094755566894228918095016925185147546406183609057814460483431305530010360095990163308025984569926497456397774023057359676545345116518407495403782572083257623472901142006129935253081835789196022398607763424854400530685068422191710968990695276295942054793273393569978394026234332955426477682398596616691736899834314201757989953640804917311598446506595582163708962616966102929530744777665052422149414425321006287695416685636092845700446385483906217545067172806038436611263292534852137717967472339131613385887594452102623384296621194759950784594177681336979300381240171834475971192393374099986825810967320946614029712293162785194764069691342383905998573409535327513230138090671400643880371531868819518366618046089529510280026331359679112040845426689130064448227887583991907265289285980974161894798438463091706337701779377402675428043404757511024899981739677351215962873620020040541363437834493940909945793179027924791750570386267218885056526490733008693011702994840001324570830064491377206497226080321235064207283100278954544427464375327451976990866098485167706807397627230183906426088222328227199270320360631275499312642088113154557089063008603481122048018633131972813265786037056614400484416278793856238269000044163975991457413525077802363706429849775255385682020530726969344749748574270542154302993137818949489859405535496159074682687567903104393721047769284130785787493263024712682755738117678869126533413883490754401751730236761168110060081213571017704527681987020963536400635391100715104426406581362020509851447351218743046293441133915818592318220715962521293979886463491672602966669709932071365947802715232397760072347112409489581531929366267702610556014954935286723591162416532915982983609599017521634627084605593400022610155783847812772686455558240693842318727614800774248407837114582788211942243043054735588789044746672603612956505021687135385808652032189921784732229292160700982538792195816585465491024896696481510687222432594101787929344388193841120873377310588849762208237179298556849142488395421750333057622190831960920846446999208130223361229673693479861321558214220641199248676780518888086558538700350493098695978798318990616508762385)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1075147476780135128662683892876481979944203754520899405373931019899858719607667621258486092752340807426602,117293535295683707425618002597225946623524535902766,487104103122063155363568342797475478976062444552686967095520502322,960866084763298995719095220484887620528316991672525366,265863855375867962913309200400767263287,40891873363220765341770689896260153,44542707091878066018081195127743034,2880264943523918858817294818103130658677308,627198254804636720204980289186590568279652147413879413443394747264831785934960703839148702588430459183680,4842063327450373032879060276910009074073703854219386078414891577491309119431774128140388340492315857378859372640752214593,42269215117469833962630544577700418,627198254804636720204980289181162482529738991372103986771872195474925424154643352255632115588770534892100,4922357907851473458932661789255,366309541181893057318068812,45434915210391619867114362443506254,489430664676032717727147068809959347130634043216604670472810307346690274140752,18056804426208970589512275409364290375377080094058535203328627258935745800038591376935933653197427,8511596051213531707768802212565786198281294242520378565975626459625796194678078269469748042506868,69726994888208894274077611261725421023351385916535342964157806284645140856931072154889673555436479093,69726994888208894274166545014013862860633348912911937559634798254898884012014814928982001209927901814,69726994888208894274166545014676430509925243036505674122413392698334190473343172038277603535412634231,1039013189845401818891260063453014576312545148801342256676590917119740283273472460241070301816,8511596058176178471369570994925037721326044051912672530469496338714281906318566417976190849622649,69726994888208894274114670158698112854375483235221781939695127745203983500653495040642058453333942906,69726994888208894274166545011473952783755591347774303170125105900051352774807519544024605992698356347,60127369418428579572068847947638240023512198431565845020031674869837268694735074416829879812105963541691052958332,8511596051213531707768801549903777093052143409502481234576614316961604860842076970183559921902205,8403950132529746254323440351421249592752767904305912407609642357019771240621149306242875492001443533088203390,8403950132529846386863893049419306204469027355698797053590001399782107510741077770210046658580572684169618049,1075147476780135128662683915109467187052892092044596860684587212302253435740319887898705785404233810551432,5449923915134233737498270170733166880831954655847162092463488011360982587645683622812036277040045553350713993,1611692281590009244450013146703256426685066,1075147476780135128662683937340644247073622797172157648710087635555532831213644212410198351790982589162125,1121682348206450054021066522562751887876751,1486422505706690099261426303436771876250257,54886124713160943964457022514241869473667837540713288613292698698002113171,8511596055689562289326970826595941501923289965430685055515791830217946344138100319609183117877909,1350355423794887020073715765645985611784861,22799092311653384577741966363108000,571203541823825930355633353746133255149710270959192978731732209887921944255453979173167043802672534758054,131243588474137588948081528987302045205343944476985928642385538433043734344966494970481774721492951733,37159741609703309749354879883780790,1481023850745009956058883831352976476480183,766335836433770512539970385280456960091512048845464251,136925088326930760595301629074065334973,1436881922918500902810149571207121400537752943720506046,8511596051213531707768802212309666704943363164471041922648939968226243322663942830899263745139392,10073617124970718547264945182624702978029170197366227045052758863250841798763062444813062120440305661484573378,2285681695678124632412100782993700035491853094490065318074459373863485663168325288632960590532,135618089923703613646759004223310348232738287948553891795353887745079412965059977337773219300868465349,149024512430268896561314660318282477552450409813800645051734974115349174382362962969126079349212488449,19472896056278242406129368826422022,1643333277851200350167818181110087466559919368892457754,19960139378827648578792758921863963,120974352615259122691546873347147604765,168821191800840131848027118312841203530778204545824,20121933163596276451316398278877985,2357306247030429951114795393828,2357312293725581489278889861927,571203542257706451638543356988923486873361826730251620508846115208705403410403797698705490462553959146284,571203542024082869583540290365108726754538501145220850160890978886281056858494918196135812584464185402188,40288013329350044787533,69726994851541249321446507401484461203305460236929455018958481799959203937427264349494159115345306446,5138008103359584011919198528972083056883621817320275859635177025821221813894562220020836324973437300290724726,877113390002290948326907131509970642595721003117718790441850217338,571203541823825927870231376820070809221508886245797973508169403606484447635012817302130761447385996567465,13069553010992042246355860416995210182237063697913593570221,1782784784843392458291260728239,42270324398794924303762783808037808,2941563158437869562961677034418,14767376976243259226904709573682100,204721233283988656893051901059554649013,1154357432746055126354507176795687071818679,334986226591490001536878426763342652344,406205100536711702266455423334964913361096241738175515069450168841002712212409,8544987156873789288240200107986589038196659567794614811347081843881118641835680915555292429788091,8544987156874760659741596191096307950853930100112144579996123060282053644145599594804015660114879,571203541823825930356847558869004019998420126979902174010450157593223034837332701767928246510052874232816,1110983119115132067229100554792628664383103437715478240006744244274594138960472552588707044181381925151730,8511596061657744683084729697071042095178868691729092732905166208183630276206409873571030390383603,421300393930570178978318568220683770516095005737560934524733924346,1536670580528625403896465523856786577036240546937161889309112568374826553331630996796735347177352722229680974585701300088885230645100321257399295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 252801894044708066231591279614098689677328592744235476472174583256387708868405374854072479925214505544390147792292164244140763723592769346126530999096251170655098338263248956680895196549431610679792739113945566982400608886456593875972349399513455612926693907903126559462956086903849278683026789762967369750971810598256047050853132281334389826542236062379247237107627194030735174678562175085526289755272030993280885606474348290578807486555102329118925905830247234370557212741969655899785375572320763247672387345295084923712578179211552192820473663836624635380018670885223422258381079663144867255397220626886908877940015836948282367135675678437717852773475892437429277819720638925528128629938449282495333046499080658453770938047622630486207699166458941680890003379125820055456785150449499732298730840333378031460699924842344357218945165803519162401980896613949265172103910279007837864382622517155002843251249927285035800542065062706417823522892807013484830405398433092904529564197576110648247152132087040317650787112759220904372374549399769242382560015105993501606485913833433355362615020629192134489552452160636638460558089981628332565028514809639972437559466408255857600148684311301424445042720384975086667963912263438438821659365712732180715956376443432532922171992291349736128733727235117078738736673901161247508243116482599712383537790264793080075609096500562407371670946790752326484007628196686783238233062132727773173384434442416874648056663248998503511129825444063396521911956220627440018956412304423045319170921988074370400458636195058115800323642366331337247063240841750702785849108815877229137620990924800781153692048252681228345023750797571292868396192147487060832215084235200619887174307514582716419973651467283667637224196033026998106876900772277970766987572683699915069405076969263753256822553467998939415511273747208651788113792207419743685503991684153820296600149577155886085477530465957835662251322320724254495265934505297961803570968486027566244665598428534866576022690859043921991401921873686846392513740835572874003666238768234003506630685450296914630699861117564680424361005852818899622186500393257760851986126300630468968651532626957977838108239908592422981724214588987408588217233506078221377175513376415226572169137826212864594996260061482039140092917571761990529221003927611970010521169086214291456546251886742254001506392357124226550148046790637746124799597931443092194261652721486211657971775845979360324191576190640629072195842077758381793192215686153419075176188342370157064222168392219359430999129152312840432331415019080494620489410556075368910550878725937781235813318816063965394607030424222922665841639716294843822899307209500433821067847494574685300531683393830831212408999318783884294519976408741141251743446230644274695362759413278344229016438425124534312674805838856437034368993277979366807132579718909692142486169780927206351238922067688654300952800981165879086350501322639346595658870763787516068510962058420917288518006671038641430235173536595458466534437197477738111850526716780823929926533666468005703119810576689987803996711623950030433431277862325363882447750905584565273048971174377040780972145739260976768901512286686756776299035518609)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1075147476780135128662683915109467960061962905921316373274577294872613925601343343193270249847498681197584,131243588474137588948081532606136131176094332100695975778779499579263745195470511028465316683325744145,44715231907040337175570,17201286002218911280770969779348499,1350361405726991632593307064793224102290452,140912772552032865212322556941645161495,190364379786527528689797573576860951731489330013230,5051103673118429267748898939952,131243588474137588948081535320012750868396857479794241046087929171863128458877634712072340446032012338,5138008103359584011939589085303240453923766050504202551831129817236722330629999487950588649514388988333499496,1154357432746461229925643386358221603644595,10147009080682300735688116929848892279474416747466690707630568917716168896568326224343260758944268205951132852,38944762012252443265240331392656655,3248592836820578433420333688110,8511596051213531655893944798374842899277858269953322573501756726235328564426733983461068870100272,7405904491031576252068854645875623870574072389060069172559,8511596051213531507648406355979845738004104538786831461243761084584969242061755661823665363854672,36348603708474949729382141777061203,135618089923703613646796059503105386696215066527834522374951277677821847730171488209067308602450093396,5568567368050663368207206353812987540949293196378990119286770336016916913438391849288147274751285684434233375265105487194,70000534789110081849263724712711671646008472763361109935200800005465358587360395916429006337973790044,8544987156873789288240201985261595365230009726100774182993175478654687409667536822606957083993438,70000534789110081849263722903460277312942919270064469174452239798121848186726582504756351034978313567,70000534789110081849263751851482586641991775162810721346429203115618014676099384759928538877533463907,16054320656095637907981559644232784567980652916503692006804577632179001113750219699389394917107046,17201266187924727652883608269268329,20122250090754181502035651380159851,10544832519685995402361097481243455565282529632310850430316,2783106833409340887774589134190,70000534789110081849263734663373484594771718935294721931725016331376230303736914506958310525435487604,8544987156873789288240201985261595365230009726100774182993175478654687409670783539635922512487798,38332820804573445251916152409958105948208353128427573858061411323713438594135725681254625727839445097501408994686,627198254804636720204980289181162482529738991372103986771872061670454232970805452121406034451489636853121,119644637841643717997961270835425092995,15482503027134377760552596943878687670984695726886853261797623480665886784600117880198,70000534789107595111531477528260088299268638407685575507211631179069151728625174185110896503450346889,1043089252548032926191305029203272987602783153905631544258091329922401427166724851018743522701,8511596051213531507648406356060730516126166466047949246954329740998558224850251688381702002025875,25487267255973578423677908663716648509890409800428667382641334377754112207652731806939413516658919314463165192377810689117527450134357460,67342092232705967091991253652477093568142018996503309661607720132315084721757224062093223278856077261576412964318,38332820804573446319909670370413147157480002870982733939249553334490955564619148925364182637307954018514483914213,166730944608231453542280028396539221876321395505088383721453206794513761584436301472942328855404644342489396805944501145577431943943077078527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28615207128689501599128387641090190730215244475035777297360533580919262683322868954155971774384624919180272668319602806284175869938497638277346944889540856548671203330357157846359231857579773036621173868167388357763497832346184218570842979040208683291584427493863491800779182085173377009622085333302075441205775955118754456246321644433067279454522185476641943730592706937080593504209461297874585469075574765200435093086394565632292510026497804896981444712158143561326689705940744112934349401487383915543376084777968077996737018387056251740006661155110213606294206674247074325252498440699952849702737816215350887711312634073302475249823653566872526383662514663749367022585118795263835874490736260477041477082809771377275178290666037465084742666277147990668085237473271740888304595778041403156075084143775101878361717544778087714320563531861500600222931559039128446159929727868393518514178793855238327516775852458945354195578169360177785271133477692172938141039129581858642526075383561468428219328627321256142010146635456787887541426993268735032935738529582280330279097583275382339256040734574691867806907120574163258211627685880986521281900231814082861691350316531509364095888180632025592672927434510704103416473175194594145298150639205266779868629156894566201649693981415463631381104365183023073297188348664880295801091333768727792321395397969996528920709694260844912044621049357466114137595445441130324503415895268435739882276459244739167495911975003432740372751071210627463323458222527405890947008284689763726675461612391925356209302861631008158617933780809484655291466308110988155071954833177410717848222287036089470916994988493890329042199373881904191260570191967252868429401734697486482094434142881312972291733878354548941298932370964639561810061700655144011065560379809699200278655618676328125490822582521547123864642436581706962326492895871253013152940625492488870223288865052942698905611685946083570315549143305844179655654336963085698495408929959469821817604788068085843304724229906843808640570228239150998598093628483983228092448764198645433255170267791722372338607207575762926449346756844221438186188951559203634271904118221157561767111595210423542969842717838313615765692044817963428277710692304060188870273704748629091770228382904855614976120184068077094178445295323980177133560826858214627999685047839536828009993104189933107396509734297676643973840380517988640401328006994362681536267346945546954392292312028784894908807374668137799303474752903007755151996936521746280689168409899033427009804039766735306512171212790578702804355960036328196679816404675707639040816274893061653416354340517659489760225476440314581294420508435162357542943410021938691969704655163334011233735739064350106392434473728850170096550760108562920457566158378805177632734180708198243288526270958094460683924748733352181332699922863169276690148513040574346572508412355785190822573544418574746238839565034763823631927027351284804588116281152913804122175305156553165773859245787120)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5138008103359584011919198528972083056883621817320275859635176659955179741283683456866244851557548070981969487,108524213413721317086845321832059069700108953167512,8511596051213531507648406356060730516126485243080112356025704763523789557223177157066130748188375,45600675622578395653851,42269215117471162128203851665417949,41378651200962255605644570260350686,850780496270947030184693009000118460968403774504092543313112049377,20122250090760527272233927831234277,319035409512424131465045829296053298966,36348544258338844324355649970382684,1039013189845401813459751047340329673457452631502824437450732458213093459708865357505542334306,4697656369090224592448015625881211613548189408899952777518732870051514575800928186956608929287381691253499778,4753999269073784573876480518040,16020941782598006619471775304838667801760338626108561422835743052496986169387316740863949011003290,38944762041267400769710189517481883,16554942617639601275239136257296921935483973834037933915700916861084480176496355430618437523711901,1075147203240287192897231105981253937347668921151278819473020333964414314986257418908553803836005801895838,3248480404210434936088977516448,1039013189845401795367237104001446012939954167332376887358857554270626127885894473793457465257,886073374391403111043590276555918537101780446831978411,285803573664171828623017455461854554028,22068687843956943137421666868930478,59460950088142475020070279242459050425899614855715773988579256,719027789233926692837835422684468697932726456758724617702771704061953149869606240625974718567561006524352,334986145461851586930250752179633399745,107677697782156332955455546982673157297491663838976164132890563,3479275619725654016804185228305548730739828676,47371563053654512609230,41378651200962698039232371055110095,41378651200962255371417797554317264,2941454345225658593522458634194,960866085833865469567835760890771610971916631667746771,960866085833865469567835760890771610971916634083665880,495763044205707625575492484693906467806410968155518893766792675404402503624666,41378651200961074779814674208368604,8403950132529445844477876802932509680835539791929974866127688720997179089044923517903545013413761698123327456,25962128094038233149460105430837217,886073374391403111043590276566798869478312111552112611,13732465152881297704364014811889153839608921599601142278116,1685199085051895914015898220603048354278323534860921597487499572258792,914748130171741404987919293325068927608810,1388512248159744229951967768179953634846700,169496124042937527184234211813264664558,960878143445729380553574118853192338967012184137246715,135618089923703613646796059503105144056695062172076370371815494501145784995871685343914978669957851132,319700023431101727580726954712731428863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 84927546526426570549706197604404509068250261957207391009802559998932896697414562812402143434008887729327623247587960460260328582109833321534092548351134753318431373275104321075194183770105659922755718270195036033946292357771599712558451028436597749707933816764452478581359708449394334613459472843548738819858667365063625487330714812857503586151906671690471935408399780812683601891180783771974884941913831323392986910579429994376570819787836255742130283148199494277913655687895834678657759601581063903867155848727027793892836414218717736704675655169257759863441770816788349880902182870386435364513441859307078058651525225710805791114526097613447514518188444370028865058031408901279199586244457646881532852940271603721904721332460551449669690031695689266067257063982539205997194492617866283627566708168370165754164712516752566627001805404653212744493113981511025709527742056075015519125175668473378926184221141201665072084986882084011514697692977297943264765705038893183674509027194466957869872130396544645620771916706442215846501037520258181173850303935499884094788814425974920364326583948178770610764619542043651974223756391595598695742466427819370683866696279790131838924582891707593652427390100095263704304517858658379254697443490265452242539583087793255198326592877399072382088208139036878819603885900405802371761169988017310433523449999773089302238678908280785223408215729880214364205950613712862551777593867642177939304453088387225175062667596820338336102478133311479875292890792181046273378535046870074507190928718498750738569503393231750394177594650672808452150289031556652738413866129824771036843852767321559849809392744707867382398855313451403522494147562527081045075626403477083541909315850817119807680712464463872509573596184592413333198070782549972469511834654555135097403783753865407633682939674622192026734455628505631054701814584393493804480748151179601696100104157788823586602409859697925672213786482377118478873563190515653364736981887116109590730977711212215283514261137795252194467477901892104663610348290231338221252245182304512975054772479529651775771127913338187450837739179814319562953531593605780181242566078410626754507470979682316732144155057441905567997092264250993792155918063780434532182422437528940023353439343658996879404055495707195150876577688269009026317287237414728736310599431915978690468406998518946102294547054529036264388328603085765938428074865840926698795612723553411111460352676209285737196660212462409531473652076343743090357142754536891553188731712427044363471601700193957543320670999812799278270316236746960959342013687996774731154598815499601836186621416366037074980546823315930414472285957585160540515136454695056993398768548335410892749425565130109948952202702724490276310801531981565089353517323756078504628244841711670119437241978378616489379138454148233862735595907891084385799713058108519704623749702474449320458636663097297989480718779911775865267493622572800013997087873850536498265138251841385264731261983225192269527580655223188)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1039013191120293106225816492594405962271715814040638557362357483494466085016428803986752120834,69726994851541251750123550785130935422253824550481681633932914758496054233185238115244519316963567619,108525685426302435706643362395799721785504840132614,719027789233926692840324793289441235306874488704421315765188078955994176137784483927161466810621933758475,719027789233926692840324793289441235306874488704421315765188078955994176137784483927161466810624349677582,627198254804636720204980289181162482799348331472762406755497604727144668801504519764470172974561039067151,5138008103359584011919198528972083056883621817320275859635177025732018833100520857093108058564539642466641938,338973910638288843731310175021873178645,38944762048520955777487551446165526,310727142806975237542127646,47375868976515513853984,2867130022761985204923505018253316491598255313212516987288757611636056720719860198377817554661707359784291805026700888260367909759011,36348613619248819002176310619416620,107869958671444557070592212202732888936385672132788882623277101,180786690877116401986188172019386984495,16554938541577748472847473415959401271543375133558184843411553691660338670347499977988433265141809,127619518404691382327820690468299188276,104664517309658822036273337643376474000225201743930151869425721,4922357907851473454532463896636,25111423198109535113332885581654124277511383157483258131884095,12533933549700893204123089383797226675804153922,2902094853357657266989951594485163613300803,330047521977629370054977604,45516044848801503605796160755836998,2436540451517046901664355395655,111663590108855151976064366860700854344,3169281252668854067275066943562,135618089923703613646796059503105117088518260886927886585792364854892279115607823448240435897498183755,186768216868048416360783676347496114252,16554938541577748509902753210728257051516313507552975281888663504526489218193610445205029894858829,16554938541577748509902753210997864748321954414188764440801486434095103781858371272077734846769230,117293223368391780953104951280168974951529421318223,40242826352383154955394987140327505,329669233399488596626911032522881640530,36348613582981044467807019185252435,36348465030176330096057848561674324,131243588474137588948081532606136117696120998525376078445271956069448408376898299758179076131520620629,34888131550802225155689387042220118,25962128094038233131441308874844247,1034831797881054128510283190178689730867813991426587091351326592235399620648934111856903318617390168778840,7258416758806454470223422759079333615186317751481035499614,1399390641070818124469932353759919488378975,10794834846150292915297037800674564365531326560,279013817936219498615447124066745743573391268011384908987460489649035543541862316867332193,108163253709888075078563266182470565121862392129634,904041075565377960457623858139114094403446387335506021,877113390002290948326907131509970642595731883597741338885206681703,7405904520630017695969287008042490345942904735177361336424,791538918739162685974868681734611899125089693408050212321470359658,1039013189845401795367237104011319643081807429937493804559854704711738064409017229160363436139,2060145019929749903983484872812,15482503027134377760552602970166117759105562991911340182952754166752689238029542795373,14674674404379469239460428492884139133164955758,1747809876437242430098969665973495267436656,4415972265571236923769334239126186433024469105,4549891071638355204385111628441567045143865458,3666789719276512315456063763177430312152485400690004678232143409817717,41378651200962255659681159054862454,8028758316631221398439829035508165547103725689,12849466351946026002420297100849654852886534267307815151740,4575734694490635975088954452095,4575734694490635924503364085888,115656466502024082693418437148129405059,4179560028158991884237173532804,36348465030176330186134239155103879,2618982591947545738260058080837899010877578,36348613582981044413735236354484364,1287202962679106736687261877935975113250463131167533197,32291636445128713828308099138693262,37848763034920499392893828714056872947595556873927482378410543156244849378754869182141652918105658773705005804906628673284239,14986323062073330168143909145529599914160593280583097562871627753350661170738213368154622064175251,54886124713156122831550202516396064319875185254492875875289911673922955412,169496529740660502482443517802074089621,196739374175603487404589658599481157783,285804709479109633116561196507926571160,895967623865973225472055525123251531756178794474940406000474687633536262666109989675043198949471975221402,40891863459698680045194425459812508,10714348990231509966298582625044178051900346038014242086475607198355584515287732395571826701478086,117293223368391777464451261618160840777972842604747,716788044491838526170687156533358880110912918426713156315702946008386800563071194387809640544285885573434,13634588975388199043094391367419139333993302822670820976958,8511596058176178471337001267349316371711328822522160824128586729584256362144865180938113862707521,31425229244021136554501199470925263824641153149255,76562286963456630884397007956684873355681029220227537447738299667167361695821336759123874477020129683,1039013189845401778179348857847196884895489342710382482590091355905716839949930334540083079654,36429733326342539663833956932299241,27748455833808976500777612638628331,290166991149301652442098156,1213337482574079236050416886912039377805979827977821617514705496156659,5138008103359584011919198528972083056883621817320275859635177025330589080656364322721140789378788380895193589,40891863459697646811283146866960887,1039013190634625883171592851116772295897555314035638888047396579925809175434567018083497650681,8511596057678855234941688636348598647992797652508607625106006516304752305420649313141127211231743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 63532358770206137402737198911818422023174942885564812025668494813273873935932448209676694531298604798415281042195593144591103798415348982626777950357802321830303331363557387515484422202221467953072466856557784836610767725048863169712928567034277463783684226754584594422596517775713046108856375655784905688938204607678122259174393651026680756692106004065299370307643820750886880124966022349661315705504204103132113861769567860367619492116230354466735735888092999318802842865498298411144755525356533631725540161984463139758936660163112004329904313506944820427331847253255644915556416153447011968049747948453543903272715965152237367045007502251736664322379232879079145270711276265786309364174673719617108375415799512879048774870725639129657397749637749060512910811783831996128044923580528249187285308873193486058941471481751299818713597703389649634592268559957515243032826211720300777454886659989827852444297731436175709557703067958356559679089419441389639679633139086473606376999580510591578511691894788588377109667779100348419891871761598974412928619366002456149862478740370840769314936201507565723591214569910540686689986197465679394665549687046268078047784530221160372491059073074163702076078395983038445039990132223811715826711910445818836328376846210169208635827236525162957304562668277399782258661971701358054020429576527684573614633450328483785963392026516173604132412161215164855269663586787110619551679935967071719296365711909406354932865361096294596289483644820805496690206384616527477869948139376881940416149621152207944664129569115899152147370048699091513688735988589086666602237526790578816865506051885919294412492514669537730612026547659454766365206134936582209237506505386310633166388137042757521376409759747617805205283039342734896898574797564441439406114455883617013621240762128148284213060370269169977012738769130406156804084041679660730160126903007087301845657683469336344412224041247981490429370150511960178162892924608112966332747641052799234536821084679862124034741018147574781399561058099292020838359495036337289626153068236209935775611533310197453094295574647824673861664821193309815093446415235402959754120713799430196516633431368780229325321824996465952159377303278309676605494224156525524813841278874496163687678646631823719225413930009780180412963754373324182980996668572859977192352994871226688642707358379377768699317079587687234082351343006010224083414688737647312583480510520940353360544208946918868858519492266873821414477377534196595381501974118245474367016870569890723030592771386642775097739479679778045273316935314245913319153190556869217052707590493980664636928067256973079292804178956642784639539345288521670241867561618648167794517253521894981257101315388920244526973195625254713177807574186121510959939026290085317625926642731438019431317963815982679467267633935283578130394363728313821097257444677856054127649902194922772417234902798956333804110880898936765402837909322729881472488773518970928868238169993793820522202548150745126412997509163069551288223410403252361042962642756718735416421716604602759250035485508311128108215903542013296551634582347706916037255866606598511122347835799670680578577319200744620684307229128344587737501701321087172441449912358095301982900697988414856619357865648074615876205830888832572051568643778153048106)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3387302585072822131430645246479,126832664872390854879344830458590368151552295022424916354013946059748492115370407645784592,4679299414620781862582054874384871418398651050607759130311693880569990841809961823125126890364926463576222349,163012483371731548945425206722978800499855671255860923918159205058322166471773065732311854288738591575274093222587601866904256551598726163089,1889930459223066488450002291255694336080574538580560005519077986210964292249234117,40891873363221060489675868712217287,4549891071639085450359005602841166739734112982,126832664872390854879075222761784727203010138576285128933630380609152758463825077896063784,4437086614293820216304707611435,5138008103359584011919198528972083056883621817320275859635176659955179747930634771789051540025710059207109420,69726994908583730068092964044650092298355684762455047738572440416512445876571461834922308590047963950,43715150586081814193030997494947172708522227451526173727107780003112619210633660709643747454125978026262414230565218236345138,921570136329438242433468261916099306944085352131808833627187751732,1075147476780135128662683937340644246601815500362886943614295863490062671592751065576383231310000560384823,116933601584033242607243033996187017525720796605241,16554938541577748539545528055508171256751770818260865715455425832436353876156647625773563542350650,289786876145964189709578563828674341691,196739374185451395802950811351068715838,895967623865973225473087590208851595799179333014467555338359016954396040107713332935843494048717886040895,135618056532608894925427313817459540244818626984962975159728271692187436445210393953465363502720985920,329669233399475295786528078589718866754,285804709508816567281951479211538983747,16020941782598006619471775084441112026933582954994914136838137174607018031319667869524044802009924,285804709479109633116561196501484120901,343615579333458902830439810956124040006,2989209807806712457513357347456443642620743,2814902813746090523622507485805807757536075,91204278293473875996579984984403817572757013207816773668612940,18423931274068818993579837428826550321358792370602351562445421657022562158120638454545317566524242,421583737267226300924482213670090609070743095025957126806167122182321990970195,354259625654010887994886139119634033492,1287211000938215508474949881725170113487281145943370581,2940209146320842284436787560927086423485271,80356661767205336419247791762621884832238187176470805066394457,204715715834672573900997509266607876954,329668746621658106478640128922217884508,329672640982946458804802848676543638365,60190103759807800357692851183305739064068024881655518824677804559957797738,364897182871269700355906439178249677677,1210126202607460785267305278600718884456940610533603424602056862305261249147362557333919083430,44645795069734112220258654709947535308813818548982597692816262921533813246259431824190165177712227245034666306472,563985859462608766649464395903572098214269193545078241275894068034559945196616194668485634806622382025712247356107698,610775741820827213448309418942473652167370183209227230907919965102212896454605687738139351983388476638141861727415219,1110994602314944519909251619801648099556680171704870388696550147815752175788116314844069031449088164473780,74557585671487696954135259295048509270914643676155802204117345928228890839237268930092365919461944233871565499329,197404719033519539136693313931167181770,40988466193584919792049501726713758868082095842847665529444532898865342494571685486549718533201603640123217359307201746938860,20808265247158301550406676911382963411170464489039443146228893371219287189935730930583607188597571871471868366187110402848090283965524982,1617090934360882125605017941937929179999231]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 147145144362030038721224085896774602369347489302411864828013399339079402368420506186635845208264194417985168648743681442471509075354981239148481492797638281866590658618720825656892571621127750958326712866217511323301977098746706434791889398871738739650909758819682115053196129076317878850091436269344169003847652793020819947942311198741585590108073256421822710394234370352802255512728839751006686679430498885115639471846181996142032536693022301113898084684939293029911328675545815691618103223515944263287057451582637445093248882875460333081210876274840195900021464098677090646853622657909436758392242942511827049715822324128038690670716712001063189553495838773100937927375239016404555541532332723436217304554278815303760192010117213782070725677587688861203533301096839050392611993123966685012781866419074237673360759216226890029198592754546249219497101860159992726366791198070649680876506449560228687666265362090855409857118518948461753688466206793835990744072530360564752793401127530925671082550744225754824046236337200682353937861462571683555342378469062617681364181510173557005047110925518580411178594356796192653607725002919682126201876729673798647989062255778365359925713445166965139422753844763360210571960205685893636044882753681145378165644890245139403148160042304589416825795017251737515872344591478503434446289014798518331449944661629691650906038329565456765850152208496510408278017519844511705063447198298157502618399838176068027626858606363848374672274344024304060832883613126060511254091376823513647414443202874918937778362750247734686305867641934595909026179936886595444395889140471376894001194781026758438067724809621661086564469617343527232680847169684363072027825646571337998946159327991411925011279234389771920353821616584649771648721574364439500298694428952260531859051791563375335673341258746290520337719632047367682472630248418950818330114645396704145969367507514037071558143584126294009966181095258332131350157491642703763920142682226347197245138459383567392020777364658350557067419895407160815033158526892959969794560973966752532369261223696815401794348840078154621945548293619256732217594828512094294573026008888069165450181355980708961886615462465064758048900762548266828251585741650144859254396781066023034779532640422285654719235289286796727742863299922810350977888183289780296590633127620359123777203911033116013597365541000934117981837988819220169759654401418310693073042650835701526062851273161861169301160173223954122984970332256801166404575303578373745062673130161816563428907943116400726070141683935296167852485903324549867603055893276959516192468484659896732957941538795076928784832949850166994579011739709088089047743106319477248053388849384289856196623731496022504844943783594142930239342830502439468539536251141107964644774383232353913808379845554870307667121845023863587983226731577600277995944939926367151639622752561991658004625333584688300385172303270659894958554638759555859866736195608194341054437)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2020866521188689999126888413329548830318490602834598011649747877967404720277569559449380695377,246690357544864127030174185625707766026846906180535655678080994475188628439797454728179034,147720483716731052888805743694883528873208914339330683788180981198994813698842785510174129,147720483716731052889075351391689169821751070785470471208564546649590547494503303335751101,1210126202607460785265096652348485868529327426267796961592778597982177604850255897641483349459,1210126202607460785269734693314787957632961805938095613099823556511649741142640490827523141114,2795052118377148746311257632075298480228487466350158066987980362864426577518887921526856237014869087754941795324844304743720581967359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1125863283348447242742756391976277238384759223678346464167628661593110599713108581684977799401756743859101739710476241526391400767860844421577952112359019709961812434879417732957087416229136048630086648557179053377789032393512625956309548531740683455128334521095264230953889970436549422823853731064295243565406310918927009097981757597020621491406515803358163473210079120323523296879849265892106501074829649731913412474292544407853691124397601031287438242713879587030121779295838905326927934458009764859337089723831227243661274547150439002555546127310354815413853800509342918950621145913974179622386136463901263054409601339972761301452218798981640468060225142920668793665117543014599351403661284713420430202487543987162368534170848457625312167998187521379383028906010982302150081330294871427806216645387394524567616833133708387851164942081055336275943659839477568690781463941966030116572670070865100723535162259175810421380110518339817482600161786659443473588790276111169036783079795311702306405708460554377346646215212254809935849151403580395651597164256100993976141705988095889012050546299072228068508769866225828581386230905249262211413908262446377879394209558412244952236299650900620947995605133800562297154685807054537253176459496528304504724052902542517281520941114067298075919563622088171661662848578860620073622957141143952940564736246657955852792428418630678561765170915545816830074010352846447840317627320466033162110027393605352701802657500028864388994317886975823955665330126825700405100475286387713987292659367303832603231210822218479756956964917177955079095822190754388127860644656914101218628664347834116072629531890215611500709645150148181711821742055835236155296130711292118313226917231756080515175412851427073473049997105593931516275630241093658552656447791710880560557933381557654813496297360139768425084698350845965410868287894101354044930750442055803779456591031795597318435930124803192806099141893181628275395014691381436434852239480379266778233531222554662970600054015783054229405859349186158859402443420754778453430480808143074917746844754268199599688529463759193805180746864643317840568815995499996706717479748477998189851117880654092915876834015616152560759163055031445092213062645765592934046474857994033802123447798374474587249773053373818246781563865190750104222851315769756800672216866255705902469128196324151545630324514607478233514204301414310632303658904219950693920543091486057636974534862011715768068951162644598403013403045324620275708262408663076096681485268478131551359466681041296470246022214628151628962245531718364917393105908975089188854552545602018822836615689118001949487570947996724184994062029464854678974991282129262101698017046641159924900876539841313295508876869848848632394461904520113367099959858092601643021239486)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5051103673118609405130481053214,353595011656118440685056017081438383647,153394308033383475172298782135956846305981967886734829039272802163112799592135132741089013310390021667,3367464108536527704703445380646,571203541823825910959723495408309499316241583326142477947820999652938101495256963580853768495710743932455,69726994851541248896450621998084655678252146402117001702614868121696545562967337723104346273287876137,571203541823825910959723495408309499316241583326142477947820999652932784339845290965507517167418311028266,571203541823825910959723495408309499316241583326142462973640465072810867628491446629106357145010757021227,69726994851541248896450621998084655678252146402116999874711970833418581607636797643614640123798466092,69726994851541248896450621998084655678252146402116999874711970840064721566749500233567274741086137901,69726994851541248896450621998084655678252146402116999874711970834082789937525305772253813405277859374,716788044491748888627277980403900253654604811261489968167871224279253463661497340728102385005703928589872,571203541823825910959723495408309499316241583326142477947820999652944083589165276481598321803868508368433,8511596051213531359430007568125568320099138965102172836268551127126291700150976274855302749335090,69726994851541248896450621998084655678252146402117001702614868121697275808946067843504262253606186547,5871927660476406895634661215468750877938522613854125819246175249830175506870110273935729094373817412529270324,69726994851541248896450621998084655678252146402117001702614868121696464433328921493073143200554790453,571203541823825910959723495408309499316241583326142477947820999652938101251828428209819291564299392233014,571203541823825910959723495408309499316241583326142462973640465121810199237110800450631069103032134381111,69726994851541248896450621998084655678252146402116999874711970833418581587824919245572629167366843961,571203541823825910959723495408309499316241583326142462973640465072806215168207304884975037813932557446714,571203541823825910959723495408309499316241583326142462973640465067361697297472287051709404865766453521979,571203541823825910959723495408309499316241583326142477947820999652937436800129432706982433294287491935804,69726994851541248896450621998084655678252146402117001702614868121696302174052092279709751625228856893,69726994851541248896450621998084655678252146402117001702614868121696545562967337723104346275703795262,69726994851541248896450621998084655678252146402117001702614868121696464433328922821274745307345825343,5138008103359584011919198528972083056883621817320275859650146821761594410157135388762627076100010615093964352,48102831394622725289039144677120007192072377252692998711264667646608797752284596392233485678125610830253055389249,69726994851541248896450621998084655678252146402117001702614868121697275729713068888091718590828490306,45397310339267269410514539588976773446186976859520591429672363677035052283841725182692247149393881532575646854723,5871927660476406895634661215468750877938522613854125819246175249830175506870678161592752943139688183966576196,571203541823825910959723495408309499316241583326142462973640465072805550554209410009186946681144604732998,69726994851541248896450621998084655678252146402117001702614868121697275808946067843504262256022105671,371894766299277471010935108312897728071163714433192684991876273021349447770727934406316390696523264844429070077898312,571203541823825910959723495408309499316241583326142477947820999652937436800129432706982433294289907854921,656327998529500117824541033861548028307518928973096674826210985333029856772763537095324580784739065334398008927825482,371894766299308831266783442060467347777044398226708825475571169485969180337739338907199430347055846339736164395757134,571203541823825910959723495408309499316241583326142477947820999652938101495256963579525566893605831945807,69726994851541248896450621998084655678252146402117001702614868121696302193863970677625674986233638480,571203541823825910959723495408309499316241583326142474954665646399248925014110426177906144240360895917649,571203541823825910959723495408309499316241583326142477947820999652936107653263286205716211183016216735315,571203541823825910959723495408309499316241583326142477947820999652936107572133647791109529487227211591252,69726994851541248896450621998084655678252146402117001702614868121696464453140799890989066564243926614,8511596051213531359430007568125568320099138965102172836268551127937588081878601102730380217265753,225985959915699186073219292574438272648,69726994851541248896450621998084655678252146402117001702614868121696302203767490991908717185426632329,571203541823825910959723495408309499316241583326142477949283527140892989521430524444209689066502260633227,69726994851541248896450621998084655678252146402117001702614868121697275808946067843504277649453330210,2923872924840597328651607569360796778835747,307070978079091239923785688444530700115,126832664776050021639913433315241183532232593339900089933696296996605383908032535941197652,4753999269073784576075499614037,69726994875986678415811289702421626209207598281800739121135879917443644292838399116726993199818714966,12358966026938541713632423240168055296501873005062968192858,109371047835201809750132762476666454565329508203923295647468589071311466323016273326337928328135159643,1075147476780135135625330686121835079684064952325599337357734955516767947309188611620525154032562999504732,25962128096456822784548699386720178,76562286963456630884397007956684873355681029220227537447738288778131620324835381070729494260445458358,69726994851541248896450621998084655678252146402117001702614868121696545562967336099628727205145718712,40891873363220617479515155763834813,27259962848024734191457988942041051827206817536685490336808045127777716935625204150214,126832664776050023848539685547051515251459248941940538007673041292801041001696102757543880,895967623865973225473998194015477260827098255779162158309995741144352617559425826138955980566129870483401,609280296867214286520520750936614928480015354159857971194963139087643037120549195205230380394282634817482,109371047835208772397096444738093381370369162303953506255848325882975535904781821538535776172411826123,571203541823825910959723495408310934960364847376774776146548624502562897430240088146001404488381269913548,14318020430711886897514813925708521526245044173,4991224191936219435176105991672749494108285781277556500029138035405971760091782524788301139250312145283428302,7339766774710052663082993387537059072971387988959301847775991101155017906067823628828513196723137948984389583,7339766774710052663082993387537059072419207824841010445609458210100533514852219405510889805115615722178981840,7339766774710052663082993387537059072971387988959703680366770464140790331525118657098931499070887466943754193,4991224191936219435176105991672749494108285781277556500029138035227549448334331869631266876730040271333601234,609280296867214286520520750936614928480015354159857971194963139082198519249834002548546895316376589807571,609280296867214286520520750936614928480015354159857971194963139082198519249834002546480607745553954090964,609280296867214286520520750936614928480015354159857971194963139082198519249834002547218639666678908170197,609280296867214286520520750936614928480015354159857971194963139082198519249834002547218639651284134768598,609280296867214286520520750936614928480015354159857971194963139082198519249834002547218639651283061026775,4991224191936219435176105991672749494108285781277556500029139863130463076814076596542808934857315088022482904,609280296867214286520520750936614928480015354159857971194963139065862969767374495804598007413334993907673,4991224191936219435176105991672749494108285781277556500029138035361370269694721278505229702831129405172068314,109371047835201809750006777969146915497580419026734922925558880902261200522039302713447267305277992923,84326752191326328996149098851960625898490644875288972447494102437248946842309572528235485683136988639899441803228,40888108580341509612962660283783163855735077120225742848238713758764753525260914748711945063628895730725776633821,627198254804636720204980289181162482529738991372103986771872150873435027823563814915655705554148837666782,35537247895951966520913191889481695,200727545010089185018760643022959128544,551688214137298088192030813812617148616907396454259144221059292885215616715075441274944428630261340979169515865747425,48103143319400040726611738728237295070148086887423668508585348235015046806107274084033585698591877951929620475874,661253249304049427726075913874065980129498342602431265631718347865709648039078108003755109666185466343491966532169699,656327998529500117824541033861548028307518928973096674825206085088026925069797742641301773252600698593113122971693028,4035255535295683132246022613360880569370715649371799326360171567139662891061159978300382998615960763546458538992939937765,1664287923620950975713233509933789797460869917592793062,5336322093027565209110229186394918543520779718203878628797336426161208399735554285845184015396237552033986096734232752104,2429075290009218385371262706727357928997820257540720264539861971520918074531265042494456151198109883845422239403357052257827496767465,69726994908579254037311299052657158729796881091051093753204842465078488970193852399672644804859244522,656327998529500117824541033861548028307518928973096674825206085088026924936004163144558865103789378400115670684643307,112496354532402129203304231190930091179697918961329848215580652,1619390227322228322839791647250633950893445995560382448,18191468802523058632625271789281859893938408027937266324831244962834752277358265968168185319829490,7339766774710052663082993387537059072971387988959301823256062447300796172334271194423566258823311994046754804,1682412520169760777466297363884065855483895,69726994851541248896450621998084655678252146402117001702614868121696545662007377011935084550677442552,397747368002151592428154874,4679299414620782029640888249084605795016042762022854576477005921372939274091236122050151867222250100002762750,4679299414620781862582054874384871418398651050607759056680062690277841928231505458176239066329972237750349823]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 231975386155518439108039537568270150782682430206642110088331918610339400402245490800741387073129816669041083839679284396111744201938564371805264227176811225481079561959987786006275965893980405492329500701040688688405909117704654077279046751197317771296609253219034556449331270903891672203807132718679249489284928726160246725295444213092703603495060599592031756147782121400934694232035668911583660101362016546586591684317786608738149176780576501755390372293263567385726254031501092741337055993338212758961874955515958521790841229645843029288453515520127789753224250302370498307439407312108174095372569445864121164454424654257531914982366039578049820759836805191248387355327076477231684690331609752570357986928027999301860666553813710903712761366939251907834254631384237874267238120810441007338082072705245323592848672363221254184842024664068562438158819579098605533523661651863950007887034054904048080050406421309080031087087426536936445173265309827164854265077785763496396833838536574633382684683352463980748336515987113659294142855992025965300741456097829016562787099013854296183490612479725617243497152178815336650209506899718787638182764894678353723370939535807312574417801139795226860324199014886540737236456311773563852847096678903657149259279769128529581561145696516886902184477138575553940311083030634504977352141364678649867707211937681495590967056317673142611200241991263908237464283304826714614758754175661189349155064009802712823329570482565172503044039078816579983749190511427652436779862347518115579326587820776402237819186371575002091622306722861921449718613372986959524426742411473960203685573383610012649463335655833544429925137430980317173349122693869933597262638565388529074615808459514501331870035741586619585052349365425307281589695592187144102771278180633280472202213677984082753331984103404695242484858404620865136595549481196382986976107682070225437759181138439660307069989031365323575426467962041936588427941723749695814779091102179879807359652869849884222200654826968669243817004864136890383472316053229125718504988397786391386636988764452906988288943451113352467920637633359526349554779349080910811470209078226229502245263461199530407658123901203299193576315905621874136193530999333743351641104271041820500771878454694540333541522289280547563977182623696451604021607395746642645812496824030776057263021015182498298642359333471011485863409664249852988541715046071572809662314878890447658309562016681730780547874736687902009890954916636637901550251860585626518563859237304567241320643073957858045438048154188057286513838282944259624764917379678392875106042257366471173579170935034030235080209452267506552594859186000587334573227881773660044871694004858761204207821013665604472395385124681442455067238918291875002327185898127163507326186422241392967993615539566383732261580123765361583690621895873992351917451229851860203439503260350680284453513187611068577984827818499346897449042502996171146183831532794313002998852960844223082685132434440958037466542545975815749529979094832882078878210039230088453064338854229483610634137570995797792463830315121614965290838012808373133584569450843639077633881924477261929060507072437253953066493842063308296574879061451051416120083370776131680507138718795218870569036937111101240508793640406458311210935449483764376728440826778036588907965)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2814864261346811340001456716493312160280576,343611360027686931152521571837562433537,18724300362002515103088435813230840129258973912360389540036415159523294776563048923803285648322562,388075961733464935182217222,8511596051213531359430007568125589712863636722814660908948193812448997262521108183455053232844808,126832664776050023848539685548256792368384696037291724189435388758757087940553860981043209,138078746989084501211745598447044625452045932523847114839723615087890174286036756000841493951495122961,573444380992369419152815990745271920343530567542320104095170678414362717408599508935314046348741769801746,70000534789107595111427735054523805098726306653271401232623470701046541371548074791901444634428157971,573444380992369419152816005570278728972650251189008180118696325230997680477484644256938930068735289045012,573444380992369419152816005570277845508669712866392778488744380753335441631392973612117848861869649014805,573444380992459049732363886897430565151578992498819523315703030377022464022587488902245269030837881516054,60127387775379220124252410606555345791046667742890869783185225775511914114492715144701061872522007876724001452055,573444380992369419152815953689089487310848433669364956353899042527656609138018065589212376691354821046296,69726994941171829658663072813455649604277983495890701686194810395416755666603791298893128368281202713,573444380992459049732363886895621424185187475594346825631036078249222359729930409815313626881101819654170,8511596062154764362629769299264960706137530376714530549295298873067252997944690286509854690488347,8511596058176178471351476382958665658262456773207069981042390503999939725519405793053673678549020,135618056532604915489566489556791951937148772270292861590938970024861817149951887649198081465171161117,69726994908579254037311299051663307255859039905660488909036950799925529278201316735729241316632145950,70000534789107595111427735054965516864919898325808825689851545578259673790163741707491466625480241183,69726994908579254037311294529197389072487050296012623569944144725002059737945141053712968333010251808,8511596062154764362629769520093875627638696284542850076685218841735415446772988317547416663470113,69726994941171829658663070099688986046228302276544696638868402491640707809207797808988603570398015522,70000534789107595111427732339763290066738784248534791341129171132117533822159545638053516348317872163,69726994908579254037311299052546730788247227660593737741450755306095532671035888390849664858007384100,70000534789107595111427732339652862125189130818077435329375083973134577523001581629230536401466011685,70000534789107595111427735053309030323722945009691731151662680912463867989171698060851879555908087846,620629850749689922313286304486987394152613393946144685223030035883056730444985308882010684625731056307986902219337773,14317759063947273463624428474746132925394792501,571203541823825910959723495408309499316241583326142462973640465072810867628491446627778029420126046105654,3179247645980662575742308888633,10714348990230660033807898865601614918839214358859104324258239801632559615130797279896978101219390,87771946927969566997132156918519054806701921130654800279995207855203678081847087695487942672215289967,87771946927969566997132156918519054806701921130654800279995207855203678081847087695397850888190144624,10714348990230660033799756350836162475826409989228995557632056375990788586087387044028526893314236,10714348990230660033789804915852378280780553174882100795245112665840962357755651399497898050826437,10714348990230660033799756350836162475826091212196832448560681353465557252504944973490764602519847,10714348990230660033828705587920269818651449025189767034770881478840446681229219137651937936257487,10714348977296977210953894734744885670493652266266363736166632993205840551963095361976626088882655,184968872755294962420655599069157865009755825790755076265256224885898807111605101000437629732784418379096690310061875210317518442149925990910,213361458100809805467082590729917510143]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1472276187734963539490014504962422687860177629321878674860200559850413147776300409666757381847147768881133465724522625838567057200025225326418938888472419969217725340257791172390742523255435069519251711085267874299087442550483492070608786066335116951470069847843386519588152511165163878351160716066984058987221537651802846667525044612703078376742842149710371581507672783797590003310699440058843388475451490667663426962842281974351915593737342822158767039301275140033621279770680405234175476461369649234441408814547672810058166292760121654587650458614152664548030724328105780951843271990733345954693291300471049501603028515335840716337820034389273584183769479462388391967733104196268523664449352531274287195045990038084738005891518745755834723724612959901651648014860194920134493788090471117711786944091578486614127551265558624341181618784946966860722640626209371570643626071752734905233516262682969754686681569183297270502737459253985297785217895631901253860947306079339959768065133156937322345042490451430668263674290436849222027688816443399342059597470536887965788999571548796852511263659071508270302830336664976331378727515192103110576673726073466149260966570955910727341325599738043085620629675226570830959099003962021426393986588797396753329455579926473793797979803257580060449352034732657597918307871250353801082452399206852461652290430777825184212574618402157022653878450065558743809614783128670790401849005975533958228828299285465269563034657324258841484024207784332488786506045298558194413396200625382446484389962061898576388546747697304098387457911564537116212552040664946365387291138227650903350684494754552792002949613012265195131055245310923619765814037903886456197087112286956259490919007656744522637836648666737587678459786651046563104809704514747787598594038863517100673593176771812295538748611289191106231687552736694079645293113415260438580870995300334509751330616412316415172526875451625639854131025693356344680571193153244364609344898328465601601070108907095433410116853591182565053370019536336622585266803070439265483057817026268626236893363913483044566781569346788860601435370834801396284854063828998037875070628553827683201383853415148263057769924650988271322952685957296427359913152977269424220816121008100597383283403541281143284933565570815769068498346905845751570350442136768353366691591043968659615290655611946046852148966040621782783370642968243380076664113875354853265485756858320855019279594166225804544862629016122050482743246519833740535442216094212582635797817295729963296167390247657544874441851667360530391481805455082281592412743350253877388808312254981278651236848058215619322313588918644496772811719133444011317561436287474937652248886123119244825050390902339329986289597077465239177096724023397757621630519839276878162003919827052797739034989905900472906056163977073609489502130502262983091596532577910262205488024538197712785721749195019644469436914650149701045654)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [19489287279121817907780141314746976200637190180476932251800795488822099794804370158506,69726994851541248896450621998084655678252146402117001702614868121697275828753108472070346651723740075,397742645635668722782942127,571203542558136666567694466511714697647570099880485389671973822222100134390616612650529907055725201437641,1340496505092867894788485802658917881487120655436481247145764569863013099232901504121281033212,69726994851541248896450621998084655678252146402117001702614868121695815396221605967821178992620319741,343611360027678466310583013600007402495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 27757885113469195618220787796592090756137638440780121017514658210949339813026644269428824222601026724560742980488587798436265864383809650083309144811613680878262359042540366055634082848614403401526178611240194587260365796377120845211171313808865281095016460650004479776876574525279220177709359984199758078635084603026524668895330785214588908044913772814154583064282164893554543040131132102290365321699008939678334141024729952388388512326145486252674518563416507008036406557106734963879367202100760088097010522002906550756169022910511132267859381252989294401319852063777178088265325447102557245439661606762640569873403822236932982882796692077491264540998151799841075104019050396208226871113214714626282572182664441733311175864753491548864090926783283654663714583606504652454872332844180979902746898962922648744294633060831335302808222282030060127092085379852611021914735894047010881801586940936850342674764188339261610490028307195261502853569840013373528911744158893628280240617196267356649863677355476040589424084395165989497626723458796403559527648647777124941654278207094164432388210940967031466865193518137654350802451900747758794100901560572574420645321186058824889061927969031306801655918779982880936759806695150921407749465254989681371065556887180213507014057803861892409591939317062967420409811415800067564879751868660329134189608886006152771067878495585500437578578782228885343293800336352297557936964943214283232327494162404152042171768568577731256419926633030467735940459706308179887947017237147985580352730146067012921958278286225631109609143674316163051790764768803491028151995964936760405922243088176867370838673999349532859389176658557989917893071164499480881041328132549205040818470045003381922127864008499451683406293958318728177434542014508029716673110332432068430446593885271286835564442236227818385880966276455546168092343792884658200760964140716676589096528411067420892810126371738383363398177193392617848751611180446677283387427298846386363069970620013382394634428448690045058874073912694238139102731406956165635951207651297827548313602805026710154606753097883815377630207071089551847734512926930883518612332251017157669872412931087971395362404242786539253553568937924662731676228875355869762141667280826691615331226008071540572818673233891355324710339623914140503043461378657456396594478586985619281700377003065750335377063278307083409187774703214675810387239436161344232503962705793235610301926564598224539049745114190986421053472806743312098228628462394666587819307437896438912837189935017523597336719121437679893769051870678703778590547540514612677942188084331533403256953819156389025284783668061467507246254943304237038390424791196566024901108507287380806034303275242269417983493244591465117872648697741718416419237316728156336563571021057740)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [571203541823825910959723495408309499316241583326142477947820999652938101414127325164918759075037564744721,329669314608361218967845431165408785463,69726994908579254037511405877360887394019024647020358059072755204695594966886985035910970597246612555,5358107963910847752079092593741,69726994851541248896450621998084830927778912033297702166326736389473009940214854510009937069456077905,45397310339267269410514539588976773446186976859520591429672396610879349174694361561462100422040262815385942865222,19974954502178250175510006791452855927297791890239967132113748591256825866105672283487,38944762048520955777485351886042464,2384668572621503274720981917584938303534527792571373444088541123246650067091173552422778806218198783976739757643593857376433146541415,15482503024420168657215995277739363373437552518411708363180061729689929250127971726831,7339766774710052663082496064315475197763585849584040064759461244285123867481560196403847882773737064030647792,69726994941171829658663070099357634808550646469720293434743979508643827890217438153900581182570083825,8511596058176482028216223201983366356945845655187240647999270690004230622470221237193865078879732,804536814219614170956497044172500507779297200138422395813197986360936728886501140754234805930897211201103829664330137797929289122962864741725154462180423167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 820374826731754955745710470243720361532774718826849009912705633656494453711082960240115638890454537370683147072721791745381287363754642057554971624952471922404139383225677370852779635685949915384585181248662347908406886757680619660666112948177451209425383250138755352242959507808321602166934541966712592953678012878012840857822109521001632096067734877648258636265326041075780744795196750452858905144925101342723659551024137627379172765672096058650469354529600937673503173366881629792122910027516239959879393562064870663458873471749580364770623962135956133673251187496809343856900312754614086631059391579288605870912522499753664250115630893147697426287121583379363365296041962097192819324659718183250635921725056326037707942553674955261946308729566732152868002470595156598951759395174927196644936783018813777492337994074452444018820176587007068261882852754330622036959032185223032851246086528156191080020294513271733278515593921822571890946939539739759620790044760694042832710627041099733891464380040844922480089591254860869690666282211375474236349922573037653391928884354408830187369112452899073317007910833148683672006804735058019528177483939649897816820606635197956914417541558556930146827841882660741587972056141240029401465863469907358291498851279370345855335254353087179942361465489737111326329212108091964140884215337853712781003034189444777949614347918116014987458086941824350768330972733018845483084479473825942788725521333744976368817119672677620737872190041897321423981023750391327664654025463343058112196601458576751414579534981395145327552769760521697341377432171046408728135847270543177963366888459575172634227667037125483680533963501598151876761345476473019691139629588971491086168325607157133719573554786876716636674352008355759728680623403301344490793635580629101177086287368908025481186025652134613485902806069447780323851976769477209763090171925214960317727510951428013577992182926285421762788877641632677282847784370315549349146090844331921100498660074349337361784132892550872834491137302207623722307896146421791839499647411081682134119177252040080435228079361265127525113270965923710131599955887207072879276494763797857967617557527428035075967141220560561562979993779124497798605098649193737093198004032468625342111839415135393573383542443317821946700873365976803620078576059181528478244294770703651276059080727231303580971567356194575710561489269818156630055650052184503599579197267947758017530975632088695552828567558845888148598579228085550133666817541323185093795368761625848822204665113182514035994568230231308014772465095722258295860277980871128416020639690013297590041260278863426397941053703423101251233947708609224368697319189075651850253753541839322786515643454634966841059579286669247745712715217185495062391251270123909571409886750850116772553538126123742297151411470008599291023899558004207467754884337190836321844532176489713)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1110983119115099467690528793625928821564972296180170679741597041568544331425581092637722925375947322537569,1039013190695334286053646884583005480485751366656280128492461606160578785213689345322701141613,571203541823825910959723495408309499316241583326142462973640465121816181817886079150540432416842302207598,69726994851541248896450621998084655678252146402116999875247226843766928484460244691895040482190931567,69726994851541248896450621998084655678252146402117001702614933457906215828303394701196830271569245808,571203541823825910959723495408309499356684794938781030023500845353457709602951797085846647497923909236337,69726994851541248896450621998084655678252146402116999874711970840064883905261746549220451601864570482,1191613929833443381265455743884410440616393656675235675557730838714907322946768013061271059164717268448884,145734091134719382992677390889279649034975012472225380749703235203189433378783357321399156005394298485,141359589685153359143932386435044406304268673610438955876851693990369527380384605474952129651348190838,142453215047544865106118637548603216986945258325885562095064579293574503879984293436563886239859717751,69726994851541248896450621998084655678252146402116999874711970840064883845838206221587158789651543672,571203541823825910959723495408309499316241583326142471961876694405516458477850671390698030148095628654201,145734091134719382992677390889279649034975012472225380749703235203189433448116463330427451096566969978,571203541823825910959723495408309499316241583326142462973640465121816181249899378457083385904781810841212,69726994851541248896450621998084655678252146402117001702614933459900301240606573273446754826584176253,69726994851541248896450621998084655683189061882175418704040630536310755527139194695190769064829105790,571203541823825910959723495408309499356684794938781030023500845353457709034965100021823517096946161530495,571203541823825910959723495408309499316241583326142477947820999652944084157052933505447177766426386740864,4991224191936219435176105991672749494108285781277556500029138035405971760093161897030211671814913835592169089,571203541823825910959723495408309499316241583326142462973640465121814852184152966850109562447100347790978,69726994851541248896450621998084655683189061882175418704040630536310755556863056773895016138525488771,69726994851541248896450621998084655678252146402117001702614928015382430505563349909234724038496073348,571203541823825910959723495408309499316241583326142462974371349788498332385527656949772555519491544561285,571203541823825910959723495408309499316241583326142462973640465121814852184152966851437818096798029428358,38332820804573445018272193530960866659521749406578762192568281827683953938076892937936989161675236899853575501447,38332820804573445018272193530960866659521749406578762192666361542299549230973415392669649591190578891281265702536,21073691100041133258692248786132439777083223129851288430804913864670537121868585433195401265102675331698891252750378841781897,69726994941178792305626751456711111986359311625305147706433699973401785419691865928842697371608528522,38332820804573445018272193530960866659521749406578762795513396269629364861751727718667044970276449408011588449931,80118163882995619851628544172552249549257681759411215188623789683596590676887968866069988048750487024698770175628,571203541823825910959723495408309499316241583326142471961876694405516460100552383242729925749531935356557,371894766299277471010935108312897728071163714433192684991876273021350544030820299453523035068660000298790609534170766,296514674205431699280439248516820577785925306156884718810461585740405894103662683977320713559465109406242742498930958076754376335,571203541823825910959723495408309499316241583326142471961510293145564401317726964048973806545705894000272,17756431249282410461685892103380120405799055944014127099033685184849945066327689699053301240280721,571203541823825910959723495408309499316241583326142462973640465121816181817876172000792233263560365553298,199442100303348863673235105198958537192198510468394633822372800246479135183806774391191209,571203541823825910959723495408309499316241583326142477947820999652938101495256963579525440770826033018582,69726994851541248896450621998084655678252146402117001702614868121696545592682734811953789155789616855,2236792832246274845609903226199936098608079664657294197469190539812362741047051107103634011872,108675438570199583424655025989298521476757013758676887536056040,1039013190695334286055413731647783864815334664157023047008289090057454404171576744551624325027,102678206864398370514776579167725922212526281570242,199442100303348863672965497503157306143962639267136562636542741286052198297313628710352861,898207642148088606969878637190889268899227037090467090546602251298414467544995257060157628228254866454527]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 167478891758859183077221604591103549888803095650747215096686678650228583188090169434754963877858389422399137367311025396866457031706771506051726850486592889008230839099573532179454258147059178377473663885595780976083567324168491781977405486402122033709284939230821597104730503645100270165031751479377359953135152001335193972667420875544707008312133770707042836743210489402919854912373438698002883051838943653347720528000534253450015125590263036780202383004421625648859206090684793044033748045465991731103917996214108463053118825988127249162735908876226089955183955980049751594906939315360580935706562485604696022029869416412853299261732844130059147977559035554918682111519750869091842121218206057661977514947907200405193133906363422535361151575274144274146646159563050395009742607676404558193566732494677995972367106276009396316386602494175264710446456818136864349721783151830542742220083858189734817647433196248690278301853248721806770478106000944448357871945579584236010921253669452069354236354986121176947863351400383155442499400193118433647951779673008811943445369268866661522001130992477505222058867187848089337726588480864124190310439460666136202829749743626748369411371957482784130971278323643823440282981703869102612188196700378277584784730961040531582412198603859111942016027969085553968995841939807110799675287841536255998524328570258761823951081066889208532894094110338859172378147266870013120503563512471683643930259889572264204317230564504079736815700246598575602203622666009149154117522867523060311863609246233040888327909121971033854978419225847724160817480950001842797425894226688165014914082362047282277464404450753929726278182894446769594117132407004466045485230840850249011396881830943702146643742256067481869408808850229388309440972302254479573209325139756816935001211597334279823313219060827763622039683182760642554889613025515140664308826312282115292567553814104116203126271361881677038873122023184782837106737147312704023133281179697884539792589619788660195640263956886016917687884084690320971017865532392625866992947419514810764289042080904586051725207896590951320811743093844260494853247626246266635078349955522147121001325787115302394270978788588411720288038618774274060522136616670478324473022027812896244386657408499233971341483675378077715141830410726744477462102170811022927523384420049478326655208859489849435064964953632092558322753849446276529575151435772675529403057143449709145885331695701763435063417895441830887942751223684297622553229587438917047057012961757684910998184863942569402605871216962379506849799871608016578914168182372077853710161962919329159564498829190873685644511720195740177080378588827339859289350523204343028545018366360636233532417595538193834204324187036453263113830802861817451654590302527607344530434954029401099931325667350204308450818015395512888761262265587235855274025200308629405162143480935133289825219793651100000871530546769643053075131872238447248964276154146708)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24345959509686140585078796081805773467243207278107281054930326513169360507817391405122,571203541823825910959723495408309499316241583326142477947820999652938101414127325164918885197817363675203,69726994941178792305626765931605757604532766384848452558887013009295977379851896406238005632243447876,69726994851541250353489356396403030129269598236923874172960198729619432685809149080750466975941113927,8511596062154764362629769299237992529336245228230744526165652619561372734082794611967082230823107,611520041609392090731078193217183372582887472891461440029399639431236877377776620823791509452304800659657,571203541823825910959723495408309499316241583326142462977659906911141500112735042171696608952657465424075,64636571177354338969110908445807343094659596415836722987361850371225208869940937669610380024777204364362347821396,69726994908579254037511405874158409667849372958288987106784468406412757268351332541657973054532336033,82973991663651061780768999976148981978583475874097197410095243080569805146783053887401882345103309058759507163554,16588386674299060867803491598582258929330831651734987946707250270661149257883001141239182105098731,9112358713290827404502315903637826512521996772198646474795294037804645330825884973190040770427377,9112358713290827441557599453293723902197514895560145999377475911455991474245717951840169396124159]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2199441180587932885902539267830081023870463112562161499837519776329389412672646625103482581800143145061602909717134970233957942728897626990586838173606296882357424280836935786125809138334790763264613932276807477085065496682170582371361537453239455203589513769585429057101681962622489211934474671224435094203395180492589502989457262941345949254746658180053188093038830171479618725388311974939804499665173893991261264306375651938979666721660514541661088674301138423817700916959034306751061555224404764443635610789416686215877786941098544671496706379812869759724141439639007296131751961147034677916212066541385918147954907514304801076580267038734928067291604167468620340198430537428112776545559632146314313409134305477251764435793553546833288076577854847405745794295471786240640062603445268807504533167331011573568588749004113381317336415319299423130697934267376481701780707825875616622627937542546714901839209423664199350508525475037800340575957821532754454484189672378896348558005432385398774779134408256085019014707105753307977203211327388522242298082364358027038795104886765857661119453186678854436090822593356985457148481780897210534886595503255412157619789581966491115604638132229507731655948172586889431584721157671680178192188613194750978659895402349356217151917083580221948922989438458591333926583741185258305647390905658901736094417610069772655328806015109236402535664299539933754363624712189613569061680753426394129862200178410014502548835517685901263290621936980791016477662126914954098435299360767400588186936131666750270037267403655406563839438168688886686465688975868098310001199678038032915751809381046629789733887601016022532902219888543451986717523806708819672387937536465188290250880110969114343327698457712289848220121932922005782561636680974118820741885640936348339273229670224177752820198282532233530991492503990719112130363815082137814809971140216108959283577218120949852977673707421656696210662287877943278032231795313722046874933844544208428277222764262433278869827629569140090145278306927941246532149954871039062574299212539832709351146607057762077433598308162743722388760414589694187278172343547527804737717370412399945445146866118705047326680147192377552570212159143383380183512445124867396748090635042689097892646665612012416066126860879367489989507352829919516193547340658409875468758448521607761936055612823633308295600853878884761257694089664197335167490993361274553097984705786383710200269887576791881897902387016449572531190645389901829659039291224986146018108856856149332657645700044485217962093608664862710867943598189895060399533789483108762754105744890209959134553245898892633768417303026038188529962162408959147386281243454245929825092644388042743384407909788770458381320182475688929844335382978940188202604609152226351647132934117522412407261633684523354100691187819133476702195333684797021)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [571203541823825928366522570380862422380023620802251815706815116864702584672243004453826770735752009595507,69726994851541251021281788099549578440056885302344350000100758835869087361447986604983257487024175732,571203541823825928366522570380862422380023621204084406486178102637128041967271274872129118485269968960118,571203541823825928366522570380861870199864439024398995189118251990353887013778541029912852623648343833209,8511596058176178471333382212313102710690759292884434559795562477885944813025377360117321259137658,4697656369089490281707328748317890229194490837881093078576904287363071558738992030367513871929079106466069115,571203541823825928366522570380861870199864439024398995189118251990353887013778541029912852623646733220476,69726994851541248896450621998084830927778912033297702166103620047130288830225404948217146499454319229,69726994851541248896450621998084830927778912033297702166103620047130288830225402881929575676818602622,69726994851541249078612895873268327361411995422471731418122388963463057451156746970009769319136868991,69726994851541248896450621998084830927778912033297702166103620047130288830225403619961496801772681856,69726994851541248896450621998084830927778912033297702166103620047130288830225403619961481406999280258,69726994851541248896450621998084830927778912033297702166103620047130288830225403619961481405925538435,4679299414620781862582054874384883179195308829710538966192526332058816065810964895872899746842148345852574341,4679299414620781862582054874384871418398651050607759056692037504434065189935801889258841836338863450724874886,4337686864567337169721181495527435799841669472698912195357351214747161192813279778558456296492846830924714732204559809160,8511596051213531381666613265847229921947482074301104270350581763550562070506552271608454125304457,490100784888460908648907106174515730550348076137587562266322544900981659845611691562134115745401927859832785521982090,571203541823825928366522570380862422380023620802227295778161262642968851119808599506888870909797071960715,571203541823825927869199348796987214577884245540468799176958246970663998408810579788512821334867055852172,126832664776050025284102925679488782998975256361588556803169922965384957442742257245600436,69726994908579254037185303688414411480554306980615003819377889408893342474667710117645809572821187255,6699966395648425841863460361487877123813956835938903516036805806176957,74707121772284708094713777375571792191729847669177450896090830404998287610479843365694948341332556507373547666121,571203541823825910959723495408310934960364847376774776144720900027581724618875428390011671371468477938389,571203541823825910959723495408310934960364847376774776144720721605281264226980574375286481876703403686623,1039013190695423216190966231883713105154701274731745837079683296327956811209161057921889581795,54886124713157127167827864385318278048176740474796826061516736509865540324,8511596058176178471333382212313102710690636675281502284498057323780188719018438740408570153646822,571203541823825910959723495408309499316241583326142477947820999652938101900934871051271174322720845445866,69726994851541248896450621998084655678252146402117001337239458788970816111086168832864329636962745069,69726994851541248896450621998084655683189061882175418704040630536310755497428633752341642467250125550,2024940593141255219772474927722110763410545078502397450423254453396363556823590804607589268344,135891462873195829333127117184904642458782329369657941366104414847247112056229476090018307936176159694,135891462873195829333001130867250352913925023571688064515252078522022483301560267151136075329191394279,16588313339013162760376114607818646595737123355830522128156731825809421273502910323184542620433389,16588313339013162760376114607818646593125701908350332615452547299114534629290789354679434165205998,612000741558580966451439399159876593254495280925288865069828473789769466320115375634710334178095932116331026796624888,9119521700718815411413698444494148936004639065901284550493208290826870791022268128007818990466811422799150076,74707121772288535850301017657599624924071928577360513079111691421360861780690453912845580158028271799802102135805,336467740111168940914639657808100991988366365931061878166264258311872774813661462691391624776748778074778560497769094078416403455]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 107935581099145563485257406927371434594079669310737071811618241783954808307878420921416410515941815214835628031703461767464245164080013537749976716893937654887027026497548244162619173640420123085230027432544580693830730416688381199367144001069051267220830035652701924317337788349484251632740893427769813668505260711890723655252840720424954457648800271269716884374486902427936777037799138384838583765196535137087538095557451615821524144282164614935607956502187127155645404668475913854164572488444149132531287030240429577071568720000365694559470937979910443303845010965369492075885263085039416871434940556698097184832346763361215959336956449049414811037389954583529858323540034378991109964666030566456014740881538388136563939551794569921619654596983646825568339784140756035667489343841997884533414786661721035835209941729227434775603115801727549048092835129131951931424243339486019655140120045680316461589804028640830061450961903232625317643421463217908996581438001248780027885522919702178104817391041485413627745926924650668517342853083237239983277903059167991111568008971354548639691828158423576798271154995903073649314564288742925011253379325306781677674367832484549369182076550895522865822663309911286321154506299492933618345502813383705651315078769769477199605661941504165816202753124598810246885317999921743275396607861553176944439188674894460826112105689620762490443674447595060863610019930991099019863464781093041055010658913430658979469549206239183180897255367600647070937297768977286230638249911692829614950329287918676381025590782674673178767822166077614486432877947586254327646183253667869787322076126176515438638786811603345275094886921987499270504370313439205958567172317986171151087158516041571606585146080478473897145182195567036267618241698846954313500215778170723871374201532398886102871160203383332297232194321467856689446787136728227171726931048417833084326437839847004824250827448284953671032261210497488396517132734558119156956937498500878670021406249431745397892890763508631231780298835625183285274597415943843120494206263489868503264728573821489990558286512499752302484547774678998295833416302092226269369593261105248343383197985746444331508064029915614505018200828781818458748542502208438708519267357326190201191014728290023617390518846992667591700566405678036940351387058836653264803476827392347546278632514294976728500248518723074904691711979638526120303393454213236794804592256158928041441915791903393666705230370129767039423952554602543688248527116267589339709682775448545461666642324551938546101786279738877820876113998348617238269962953222276772897175996854364842656319192353027348017831491446788635051265168021140652675539173138710747190024241261745612465471332507604642458191921854555376684315199751759152481678793161122516468706493615055797139423511005916077196286761568537712884657986923368870865162909202928030666212699647956204688205237019143031078162629190165353470662375496420056772254451167486880570115196574354255685381221455948604198)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1142339545505621324684631480623764604897880489878984943594946101255287226574269482596611649218348262210684,418684648657516073326711007144144169082058585491493658553676810065634912093323305728281377433106517183310040299322696,173312929573668210340070710974277905789004685329912240193243747523372530562460586404002673801039006503551696319750761354539154771,69726994851541248896450621998084830927778912033297702166103620047130289008491189047192902506454826326,4660468099328255805313460471349663513983073344346888891653591732127255606136108332939738661542619474927071843414448389467,70000534789114558426235760064631569307512149302060798253530677066826579458628768838047831738841939292,8544987156874335663866138483859843588208933101489946311360293077790606383767420845317217901985118,69726994908583730371649804366796297681933631630608445100612990137744679687441521603242979318296591711,70000534789114558304781899020727992104272192275605140217010794223165803722132148542951743629906001248,8544987156874335745385584079721855664407429792051684010242931586799141837667920641657563850587489,571203542558136672038918111454463600534849784292410896978976824239333368930768946812656731879489436499299,8511596058176724861827752964148861120905347490723370916807974116150446588192165760105289433070948,1039013190695371341334988372555486821048844487374579321051388188360918016191016767503944760677,70000534789114558304818954300523030567748970854885770796608184155908238487243659414245832931487628646,69726994941178792852054297488202909546435149362785598376593096137461943676193350934755170524495723879,69726994941178792852046886794491761758078175680213423470021160014512185378930898815339447408463560040,8511596058176724861827749430414283414001827855747249900297786392339954000881083556109562583039337,70000534789114558244073496138784427027737791568437511597762686066094504125403810089454368429088816490,8544987156874335700921421812592436621756171548715527394587257475193165246516208382618922068852075,1039013190695371341334987914228163345353459288916314799091043904286343393646182527073721105772,1039013190695371341334988183835860150994365924705473711913973472900907058407009399778673016173,8511596058176724861827753074563322696220792769782131205696871540031371570707080356465125208735087,571203542558136671043725248172185660253163595933100080673625473764917008214529209386582288794337778187632,8544987156874335700921421812619404798557456697199313417716903728699045510378104057161694528519537,1039013190695334286055192875764688575520314720123597277636352921303461696975699931576932613490,126832664879801548590290427445694555433956317989251018696552207858470912339546915450502515,69726994908579254037422463980459616636129551784510431202447490503563320221263728807688713230193114484,8511596062155614332175736167015592922122269583804101330494094770350494849086713607546527291653493,573444380992459056695132282247555875304350272154617208478579506162456091071200840692288557430077541956982,9780049302123488751419500021063507025055869355396876854095026632145492081742713348935725062400470670391754106,777481973503211337199932912119782005810565319205366293753597745878632285996073234164565142022066161431459577191946127648843832440116018021514629,8544987156874335700921421812592436621756171506809160107360292984378234170256773725604688158637446,36672904358092898409111822608219527,38483200975584932143333660477315245604225673826466817795670743158714990699197370472397393936166125552831383584143,12721091906643131255419430092981722078175712280365768899418670471757299798050933208428534169517557295140284534587802000621484558180793751,8511596058176178471339715144440815970041568767483301946968897745093275948341742761141389970488823,38483200975587119861350440295029316872175194597069659917404927340263129209157873324993048710189880039099655634431]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 32061892343893874558726173047002963786038502395010632505880442194948310846717522060242647861610315276535333533003274830216202247401850995010749201055413275755236472018725298252747161205460922850389781839044740501576895967599341461917171389342510329069536805620057558616922916271190614101678201805163964557451233634278099350144400923747345272727692370179932097368484213375831427026849867052049162761119107217491829094375625654708787270128783724351902138301327505866770320404306750313366123943168717796421864911163041648521689935399065246208204716467491146042578102398481488603654754714775803628043608985462953986950663962563341020546242566696933727986919223486569218271520051564988885777365813924754587497356705185515186829335130688186507754046564132323604603802599075962552002706940988578324021707432715562655537623549965865053311085352750335625625224316423210151050011580883444331482689212828747270801751985052544088330015670271750597257048897278508273716914502847128821649708687385290213770843401205924160084961313101306038402610060781786570004447555398075320640526932435774597525303532530474794163102570277622590136346822105201049414228525834354623172559597535850593849832061358587153133074700683933829400141474695259459862929701538274495657999186178008110156609881870231337047170524784534255995811613473199988625897223810729831461120165662820290104773144960229718462698515095890974814786140278313709889022801177988574361070303947882613878254881127264645516853345964566784129453573593962277532760675367608755721282164661315227252257648504420164889936179076706153098760729306403367288817851864855947606071230831310748729077355877161146078201181238452094692907085566373593434634968853769947278098348740081589803501485928151935303281526187146447704629689032800400208592865331892503840457941580974907138221393361357914874714544703883166118738571230883587700254855674494370868856845485186532968849090965092000894730417223846720368375402353723136038656269009964321041619840322077651649617769752275983436525443944629207334234034036959746340406885015850174169261156623310798160506259407121092469718968730606835257813867049673868047235262515792100511206516371324160582886950960727179480193613828312335964007098306861213031093531076370400759222923169014489506022439665280064843941254135114056670603984447470159010552356106254412233343491222141377178154536477399137674969206015250479584961208114056379090585928944209834990184882768763094793821047215357347194049247496069048024403808201359473081566429102260109659197852577360244415213870280657971521315856506141279632590906130135826345153624550726673838707210849591235874723699105236429400453004341944435492147979433269240055203025389830233294769336004304726470667814402916632646301486049673019078110667770992619157468716004949495287578192456815729944472697600683553249913421541458225128212423487949650241357332138741416851073074126231989460206770233688)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [69726994908583730371649804365139838110553761461155722574135830873087570835284555664043190180319968774,126832664776050022412976445414614247426116817654345968583508570731833645417199511030316551,8511596051213531359430007568125568320099138965102172925596757827578036594307287226041842708626956,1039013190695334286053646884583005480485751366656280128492461606160578786246797085442983444018,13630809339459857418953168171154995,38483200975584932443715002458531255884430250859827563852307365086470380342958774092600641160772951710351419883063,8511596058176724861827749540842224962650848412796976409503229140742766479347833781695716253613624,573444380992459056695253699053319983789161911864628595227583390438701125232654817517276112405008826351162,11374735896391553136313417082616315277590609504,8511596051213531700358109053261137941079923118695484802201697145713964997769581867394761352134246,6369132329543388094875130984432569532143135009565579793124305767731364270126721339618355599827725755251029002610076037110576961355505396352704167535,8511596061658291058710669729363419873721174035968240030557889475376240299130198247257359085846330,1039013190695334286051438258339001795738603109775574009338141763156761319272645236025553174424,8511596061658291058710669618935478325072153437012146234125482236158496744404013364656971505057727,38332820853852205650104761212557118863629400106106210084915524454615404019551021162766188997400747250026478157792,584063417254249424943521958663460954980982954197649651376696912831289023774443777259321398332887628582452020992362664509761931870729548519885035626209964126039411084810106572784467090391347347455]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1082019148805221905743085060105222863921621690871216091978036031359015707977893516165464845393728085819834763056171008735224211722180231169348338837482881119388979875245057638910705090541711440983121687069335223688199577696013225122412119029869536537972149146586290870019440679162521800559773076187686523657179681039972695196876315986643745927584334037295328678573995417288999485651746356019773083409141299116454540606566076615559627887088901724330313122139247784684345894754302489742029296077459190083901950883667097478460534528196432136496532139325975677801715570228914186603093614129125607323280934424066790679212033895730402453530989527468882398099948493780668639305824787253486245121892668643119741839923940400548166322751777751699887789105476709348603779275313995838644775899343304781287600502117460994807268726400380518525509178095799331219168342251450329251783677483497025245711704858970097878702779730496755951063871001678269496801964805393573115041841233072079564563423306909003487742868055110638892710468582118228874209877407299761359426960169554999151593170539947451943693285232814919200195946728393276396311425094835702938896184765211620233125429981848101374700202905582008841099239587085228789189094710796021457710137799901833441705813828156794857340660914743121009477548753574267219271938554437790629012651208585512729647643991142767805743462283466795759527542250887644299165822853459467270126445617211700791525290248976707599823187648471050078029935997758516133181040953044623389556805318153533790994710503254915803720885023424564964197974088084460381373598239516853181956242969941236664818238649237533475320183778444287573413870483466588443765210275393831561475827699666201866926659007944917817568209204403540757271774479490273374028076535668658690259115800202722812470256707910738967135940505266425021944610345538950431042021565036548228481315879734945000256848731620509769492484197209604088759799889394657229776857966948353138421630353917010862012678317980910316461188029368605727586553119168864844881859624296704199941380832496241508676555990568595886633090145682884942474644099549762744988496020113073420275365945068477968770161186352945693891967353383154674254842275948966466438933944829243521712160607908046873467321510870151787731952108007769389509965802683214974447326904421712590478154071547894513226428290483526390430412833129656841328480318342089223278962620324023436374217516977822265296563577824070723666338145577789654897194198484192561004105381644384537216284000928465526914173575359951641971366367129991173697497262654087302670007183221886832043501998647766320236024436725593766492533214275639947222722625832109244579698672341792634292595809316289086414007065501928080521233611179497838031707333005196024142604486258500109850771315310024821486165995257941321774120692442643174944198185602098014517212)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126832664879801548590263459268893270243566164678894407952231376707679076930057239965843589,4476672895275012006217856958598,69726994851541248896450621998084655678252146402117001702614868121696545642200336383369000154975813767,5358107963910793603324003729557,126832664872390854879075222761784727203010138576285128933630380609155562440981875785842840,38483200975581104387746430640046748984222056388492956633135915941627881261920991872200871339811207647323593228495,15482503036180524277230862153538174707398698556675430778031052320453217555127405232362,8511596062155614332175736166584233775447859347089429089101780679572300538326064447848869527666964,15482503024420168778543985414051793044925415679591160041741217998203733134820946067845,1039013190695334286051438258330773669835294021049502989944679437989321505321098492326011060615,38332820851612460907926960482715911361466697404160382381679725865514676653040330657561544230038785217394446025108,69726994851541248896450621998084830927778912033297702166103625491648159743504186019215548602625671574,4679299414620781862582054874384871418398651050607759056736936296234507857155816819674804945763469117597270423,1039013190695334286051438258330773669835294021049502989944679437989299744656345429000866349464,8511596051213531359430007568125568320701789780538991541020584782264496511008143344488553879028124,4679299420636255572522551855399551144343840502143163903139449893614931653973337638447794530859347456439730629,11988294965258456618580887704052550485094427133140961344810880506183079509747052395532250525683242245617007517118357388020345624375212607809161118162,4679299420636255572522554283772731655526561706429136347468659599467166793986107575963839533823647229178659310,163010666047542263796400402389806136293324594091309275000435154182718605812570848733608935845720724530225581830344357234184783966687377605119]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 491215029403496669284235768608709497080493858607738401185178758797771825566728609507898999552568058120176469590941635231773897081552876786224175141675537638828215235168742801895656748364408743353755470019617666571617001397790351184120705077015831589224230665997421841787368445344700668758526330078456122207931272920483935990681263996359504261405166473665126008173264206173271303500295450049309935861450955945771656024633782068984518586424619721459234650942611348204221173185285874639889095392225876888288108087327114293862831784418288638852581203272396116855582533424691628500376834690006885548358487162607292430522803876715333416797298542502866730506665447322846611354221540456210054061710414015600772139521501512322876033432116765468027715344054555032988622076320785519514882882357888155232552277574114780742478449184213596185297286522211726393037118133505427743627669642529964905848140807313665200428355320265768428868432964586539747406202348400619989048521663357917877732647528363466060447557132096673180767967633435373499008079915110354319905811862310486737342114894035324059080213348711642196313406688016794445078872358612503538698469382806568428507645956785043657043991406908255009742970512204872034720934380135996674230420886358543540782083632789196348650831565812392256729091849738726914179239766377712312576727173289624363628415221316160705701648095366358334030443730509602232885962845026133379099075483516943395075560761726123146697005920558002105338586547272146691415791846737072218831181374732815749189031589795792437826940555697040384782346070512497855601170482110823092963623212561771233361662621185388031205146104237807138486921557765352889532217740108233449737971049117694574598611380654371174048198051131913824046250256100849870944904167444731392930750202246708281151796780793636727577658380535960035010371947411860341425381214372661411314748045151736107496115588162010363565480572083788972430613348943606486154478883052248028596792497899148137513892246107121865256769315515242603224671895789972412006592894411826933887474244677739431679766201453585885572652017574712167724993183994358002893184745746028720956402090127307208909189034305200760395387228670924599035621700601052894192727609125541097277418864862888473409985355484572411380188623339816821529734863056074654377869718102288748804126682496730184485854988707553269962007973503485399705587726395254258247339869039585539955713946263651231227966288689827379985695596757117963939586537790116011469299688368511773014756154977673252208769681425701200603606380815545200022708597731754775222736305920555755823483472692174618335672159792221309724798187821579184319142673176261759730443522929226006363473706763540383708056019879469953581868187517339086611760942590916834444613717445489352288639817060007488516807891311546938674180785335811225661228062780819472949858743575834189620884625537184829344495932)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1889953982473165119289061923552168380546576235157679243552253628716183839622415030]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 183 s25 16896 (Replay.Compact.unpack 183 16896 2365474557435036597397913550795447019116561739810854648706355917166639069306866851486022178170681460405984811737815056284174983255190356884997109347061347202422910536931921512657769729442050726818000380742995656410979951185962457420134010178661153071009180665778754386129610845371875205230983332501219047340598529590404450037708721366237665392280709052114640662677183156663369844128307587782994026324859800673894130658154429640315492889721996487914244209105594553204619348021613068921104583875693442163158830119019256926840601784628608947047894402766678429920192498133871793696825726236166635559908434839166029211953063253730228741020318996976378802146458676279772548251980618493998980570129273643933628425022386973985358126987513049482604512297017251394098010767639705331376541157592997832072787621653428327558820762699871597560136518369135429706737590291552097387930098359161427139495956265809580492795083517353067939205704851270954892653618669677762670455829507785651243742428808)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496079352815008428016106565932131867091100476295610376 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17078
  rw [show get s26 17078 = 61514547676923695490278496079352815008428016106565932131867091100476295610376 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496079352815008428016106565932131867091100476295610376)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496079352815008428016106565932131867091100476295610376 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496079352815008428016106565932131867091100476295610376 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
