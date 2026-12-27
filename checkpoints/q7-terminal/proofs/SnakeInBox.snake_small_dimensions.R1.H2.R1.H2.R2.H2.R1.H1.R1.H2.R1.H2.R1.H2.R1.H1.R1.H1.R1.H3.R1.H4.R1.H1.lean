import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535120011273) (.fork (leaf 48933166587913) (leaf 14844413698051))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 31339638366229) (.fork (leaf 30238650343447) (leaf 47830836387863))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))) (.fork (.fork (leaf 4325655) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 61027123585039))) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 63225878454323) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 35737953558553) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 70926620696633) (.fork (leaf 34638710399003) (leaf 34638576115739))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (leaf 35738221912093) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 46734143692805))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4391237) (leaf 47834058006599))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4309319)))) (.fork (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 61029271330887) (leaf 61028197523471))) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192777) (leaf 53331750363153))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852))) (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 53332555817045) (leaf 861672762837914890463374573596))) (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 53332690001999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4292959))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 4227425) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4243811) (leaf 4358499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 62129856929871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 62129856700463) (.fork (leaf 906244044492249402425136169038) (leaf 4358511)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 66528440377431) (leaf 926053502972486242928262037558))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 926053502972490749276668477494) (.fork (leaf 4260215) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4301323) (.fork (leaf 137996964552795) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 950815326183454880137059500096) (leaf 4227457))) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 109411004637315) (leaf 92918464454791)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985452865374135659451705769998))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 4571535))) (.fork (leaf 88520417992841) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4456855) (leaf 102814874558491)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100616656707719))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 101717107876007) (leaf 128104447402121))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4506029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458746023)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (leaf 4473269) (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (leaf 4571575) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691389089))) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4489665) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 112713432342661))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (leaf 1124119076801860423673539772486))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4456911))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 132506252353681) (leaf 121510330671189)) (.fork (leaf 136905641107669) (leaf 123709622509781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 121510733455565))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025212065) (leaf 123709890961569))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4563499))) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4555237) (.fork (leaf 1203352075904991068102371623014) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 136905372803241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902751813742) (leaf 4456943))) (.fork (.fork (leaf 4489711) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4588021) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905641238745))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4497955) (.fork (leaf 4588025) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 100617461096501))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 26 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (.fork (leaf 15033524320) (leaf 16107266160))) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096))) (.fork (leaf 12886237248) (.fork (leaf 15033720928) (leaf 16912769148))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 139650862661696) (leaf 15033983072))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 139651667968076))))) :=
  ⟨⟨⟨(jointC h 16 0 62 0 (by decide)),⟨(jointC h 16 1 62 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 139651802185806) (leaf 138552693194836))) (.fork (leaf 139652204838996) (.fork (leaf 139652339056726) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2531339))))) :=
  ⟨⟨⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨(jointC h 41 0 62 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3514507) (.fork (leaf 3580043) (leaf 3940491)))) (.fork (.fork (leaf 4071563) (.fork (leaf 24764350480) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580067) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 34159984704) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3580099))) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 28523233392) (leaf 30133846128))) (.fork (leaf 33891942512) (.fork (leaf 18322751608) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 28523331708) (leaf 28925984892))))) :=
  ⟨⟨⟨(endpointC h 47 0 61 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31073468540) (.fork (leaf 33355169916) (leaf 18322800766))) (.fork (leaf 18859671678) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22886203518))) (.fork (.fork (leaf 23691509886) (leaf 24765251710)) (.fork (leaf 25302122622) (leaf 26912735358))))) :=
  ⟨⟨⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩⟩,⟨(endpointC h 62 0 11 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 55 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (.fork (leaf 32684097662) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩,⟨(endpointC h 62 0 25 1 (by decide)),⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 50 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩,⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852209157) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 44535120011273) (.fork (leaf 48933166587913) (leaf 14844413698051))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))))) (.fork (.fork (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 31339638366229) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))) (.fork (.fork (leaf 4325655) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))) (.fork (.fork (.fork (.fork (leaf 35737953378329) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (leaf 54428443107331) (.fork (leaf 29140078338053) (leaf 727958917284696616160911966214)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 61027123585039))) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 63225878454323) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625468075538427215415115796)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 35737953558553) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 70926620696633) (.fork (leaf 34638710399003) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (leaf 35738221912093) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 46734143692805))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4391237) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4309319)))) (.fork (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 61029271330887) (leaf 61028197523471))) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 53331750412361)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 62128917192777) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 841863304062557166928214392852))) (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 66526426865737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 53332555817045) (leaf 861672762837914890463374573596))) (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4292959))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 4227425) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4243811) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662957) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 62129856700463) (.fork (leaf 906244044492249402425136169038) (leaf 4358511)))) (.fork (.fork (leaf 70926084202601) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 66528440377431) (leaf 926053502972486242928262037558))))) (.fork (.fork (.fork (leaf 926053502972490749276668477494) (.fork (leaf 4260215) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4301323) (.fork (leaf 137996964552795) (leaf 4268551))) (.fork (.fork (leaf 4235779) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 950815326183454880137059500096) (leaf 4227457))) (.fork (leaf 107211310260227) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 109411004637315) (leaf 92918464454791)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 4571535))) (.fork (leaf 88520417992841) (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 4456855) (leaf 102814874558491)))) (.fork (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 105014166282395) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 101717107876007) (leaf 128104447402121))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4555179) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4506029)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458746023)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)))))) (.fork (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))) (.fork (leaf 4473269) (.fork (leaf 135802505322663) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))) (.fork (leaf 4571575) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 105015911211163) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691389089))) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4489665) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 112713432342661))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (leaf 1124119076801860423673539772486))))) (.fork (.fork (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 131405532717199)))) (.fork (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4456911))))) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 132506252353681) (leaf 121510330671189)) (.fork (leaf 136905641107669) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 121510733455565))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025212065) (leaf 123709890961569))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4563499))) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4555237) (.fork (leaf 1203352075904991068102371623014) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902751813742) (leaf 4456943))) (.fork (.fork (leaf 4489711) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4588021) (leaf 136905775538359)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905641238745))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4497955) (.fork (leaf 4588025) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857)))) (.fork (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 100617461096501)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000991215671) (.fork (leaf 15033524320) (leaf 16107266160))) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 139648178307096))) (.fork (leaf 12886237248) (.fork (leaf 15033720928) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (.fork (leaf 17046986878) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 139650862661696) (leaf 15033983072))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 139651667968076)))))) (.fork (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 139651802185806) (leaf 138552693194836))) (.fork (leaf 139652204838996) (.fork (leaf 139652339056726) (leaf 139653010145376)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2531339))))) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3514507) (.fork (leaf 3580043) (leaf 3940491)))) (.fork (.fork (leaf 4071563) (.fork (leaf 24764350480) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3514531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 34159984704) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3580099))) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071619))))) (.fork (.fork (.fork (leaf 34160246880) (.fork (leaf 28523233392) (leaf 30133846128))) (.fork (leaf 33891942512) (.fork (leaf 18322751608) (leaf 28523298936)))) (.fork (.fork (leaf 28925952120) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 28523331708) (leaf 28925984892)))))) (.fork (.fork (.fork (.fork (leaf 31073468540) (.fork (leaf 33355169916) (leaf 18322800766))) (.fork (leaf 18859671678) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22886203518))) (.fork (.fork (leaf 23691509886) (leaf 24765251710)) (.fork (leaf 25302122622) (leaf 26912735358))))) (.fork (.fork (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))) (.fork (leaf 29328654462) (.fork (leaf 29462872190) (leaf 30133960830)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (.fork (leaf 32684097662) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,36348583872420101510567642270797828,186104251986542214890497141950568992774,186104251986539797038821883895200616455,22717804197570936019325552790081545,180786690887057399296261342489443831819,180786690887057399296261375476134842381,32886730854116157514563312765433374896712696565778,40161567950068951842328705229721625,289791500574969112473477099017311227933,180781498580256658232740009300354928671,43567269502090665129625028923592737,180786691055417244786286724495748370467,3169205089899514502266808700964,281811994949073091083036218040371122213,34400878286054996355003299541553192,3644650234838908657026756775979,2439314167801031911181859215795346656301102,281815159004971260743622292214492958768,337644682622678749505226878858565652534,42269670743487100654289191162679354,146314006590,3644632100508856551023087980614,310731422901973498258526280,310731423982984743921651785,1677031139817766893050037790876274155720786,25962752021863400093065534578921557,34401264525765547754731697400451163,43162096766047774152942870219264094,186104251986539797038821883895201075295,2308641084901010426155525582032168899842144,43242750948432238402841872903016546,40242836255903469238386607994998885,285803329997958015855437189731939979367,337644439144637868223602263186231660649,32454242362093741088905258800255099,22717804197572706780649241734025341,760349891013496714025773096096321950924712764856275074,4912455596463784758257670164612,25962682735907564155164629111148682,37321971159045143031472553543995532,4437082994599965164110731022477,760341120219373510069379499691123885335545539798700175,2341300881777161219535163002771723456516244,337644439194159096572332202881644892310,25962752089563983807211123655053466,904032306555553959086944797447808493758212629883981985,4952060006904763897976056320162,3961659608259324773984574607526,281815565128544398711162796566763540648,35374632025900666463176820036079786,32778889669976225331238991000703150,4912455596463820795857493037231,370210605675735188022168430346980233394,44542568424457712653901311507501236,372204367044940739490769006057225261241,3424329589804749168920475707445030308054542324329608958339328795054266,40242687689799242288995239051301053,34400779250852148744550678072135871,200727545010068633427437175704557555905,364893693692595524530553202105858855107,305741587804222453912633502745214980293,92814275324935894278573482738268549312776205439176,2911758290802529200292499755209,2373977959347879584934389398718513078210764,4476666848432088471460024291533,3704068939758483449699226030286,2674044785497858175912212893903,24502874109260193320881697697501393,41216362196644038415060470910030034,3486193907448872446047302979795,265862475865002157194043504385235357919,92815791775625346882015995341785819236508169605344,362235237938739197499084771006273753314,34401264537855543892709526683783400,42837340469862738669863241236418797,364229079932416571308440481596694270194,366887535923986403054248095717254959347,44461359499843887198057040104984821,45110475893359959425771834543509753,45434994447018386152554990564086010,138790015227,41944676733798531495709248820711676,42269195287456958222492404841287934,145238626559,359576781709455861038937973864737476864,359576781947169365753277156885713064193,43893452030941640426186517068976386,146312368388,362235237701025692784745587985298166021,42593713841115384949275560861864198,142013075719,42918232394773811676058716882440456,143086883081,143085048074,144158789899,144160362764,147385389325,147384996110,147385913615,147383947536,147384340753,148461097234,148459655443,367552149684165356276360816226419544341,44867086978116139380684467528077590,44867007691916920606535985130705175,149532217624,149533397273,150607008026,150606221595,150605369628,150606549278,150606680351,372869061667305019767976044467540922656,372869061905018524482315227488516509985,42269848960903835281478738002481442,43812342201985809133755960339599651,19148456740462739700920832449974564,45110416416619516040888584421904677,19148456740462739700920826275926310,44217990394058842542234905365319975,44867027501375695995801217406472488,45516064608692549449367529447625001,168831103921424778598484417481879261482,45110495702818734796936891365200171,168831915713052648785145562319149011244,25963197756440607443559670334099757,40242836246231619887554211526119726,32941148949223585481769405296611631,2363089587490082194938460263115617436504368,37159692081219635016118158491750705,3169281252668908119266956415282,3169281252668872081673844429107,4437086614293784211702045217076,4437010451524426632295009489205,3486193907448908483642562449718,3723878398533908730527935631671,3723878398533872701730916667704,3723869935610413541557664485689,3486156430305742534773857849658,3486193907448908474844321943867,3644650234838872628229737812284,3624840776211147409582807519549,2674044787859293618926168248638,216680227991626147812073671582868934975,4753999269073784576075503767872,4912455596463784758257938600257,3941811461496542637806823084354,2753282622960706511864854679875,3466384448673483194015612342596,3704068939906147474281449853253,4991683760158784831759117455686,4991683760158820860556136419655,4952064842608042356492755145032,3882421770796710636236935663945,3248480404358026903089242706250,3248480404358026903088705835339,3446574989898129970780940669260,4991675297235325671585865273677,4991683760158820886948710453582,4991683760158820886944415486287,4991683760158820886948711502160,215350837716757361802056450171237142866,4753999269073820613670764810579,4575714142308998702819847901525,4753999269073820613668615754071,3803107770711970549684427034968,4912455596463820795851050586457,4912437462133768681051288768858,4892646137688395506226247962971,4120135273887592216790255014236,4892646137836059539611007258973,4437086614293820249297305211231,4437086614293820249295157203296,3169281252668908119269104423265,3644650234838908665829293298018,3644650234838908665829292249443,3248480404358026903089244672356,3248461060364195340917863092581,3248480404357900795702069694822,4496476307207441694694159094119,29856826167367962444069992995918184,3723878398533854687332139700585,25962603507745050016945417319616874,40242687689799242252902669551702379,36348613544294680262278551577203053,3169272794910591342927906902382,305740695368295163999969028906449015151,34401264525766285732600836907078000,28558900489821458225922484426281329,244597423605431251003163463579737821555,92815524346369336322367099836121172859620509553012,175400714450346771851381695739424308123924785664373,760346967296467520820031565527300628196470016733811063,26611551472501989533895802172477816,26611551472501989515868194491076985,35374939035030261663501614721929595,244588336937369961579110928389862035837,10544766670267242386942714080437423178983288814222006817152,36347989610424589072672802137444738,157130338340923956260304210153492876997173915685253,30506011840787713996911619969028486,305740289611161948329642283204863234440,305740289611161949215212099532488085898,92814275324935894278573488783045275381707283829131,372203474579307724337596985681841820045,3479275619725248328983523385117586881175982479,244591987919657472651178308204752179600,40242836246231324307301269732037009,18912333322331181515754800965945748105815396755,36348613544293942248382821322199448,163707095806914341065460975316924850280854010991004,36348613544294680244246560344674717,19983809010724697684683687476414479662195315104,36348613544294975356125141701792162,3961659608259324773984574411171,36348613544293942338457013966606757,37240900967143111301280301044535718,3054543353178632075597302829902662729666984,305742967057593103798700479629672976812,281816538684205374434173162794622652846,37159860451945310204367207345000880,760344775445457603152831351211162691139635781748855218,3010987210212751952273990880151396398600628,3005542694857550762757587873009091034943926,2308629786381926529147720057935600102412727,372204042546194121397460360335843201465,32453905642403350847595833979310522,265862476172013705378482625205320028603,5715926698199603072784978719195170321350348924670300194933739407806910,41216362206313673940457628393935296,40891873368057206490011954241606081,3666789717468756055520180534594975302442822852179804280407148453794246,760353909696935454087900484737623851425899369254031817,4575714142308980684023291908555,47489730822237565450709589855320293242477733425583309436134607643176473042,265862395022569459364706778965074809300,305741587804222453913786439643521487317,168821191800840131848027118312841203506587338117592,268524664176451282985383825773166531033,16414992826172372786782687032019830715854655968,36348613616830967308897256181633506,36348613616830967416983647238525412,36348613544294680244259755021210085,337644682622688423272967090107370574310,28558900489820572764194761377583591,337644682622688421649509459045432300009,36348613544294532688325962169225707,19983776343620637429534239497645663155725275631,29856974723799896564157659196330481,40242836246231619437187652528804339,34401432955729326045929113350574581,36348613611995264138558121526694390,2765985240045063563448456260643141984326135,180786690877146625427060645501893612024,4912455596463820727671933407739,36348613611995263976402144514281981,40242836246230734317731287641002495]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 97838376653982742273110411622142903501924635291036295869618263897439111425454215689220556071471870057187111445548400292711570927253271456239624418642892998489934109713735679487084598441891399912688889382873556920132610710369731189357352142580724551021676214536324637822089095855332187337365176933565814769578254688610146741416055134308335419063783686961806662566771020152797147029525989009352321333453038063190487642226558934902484589091531338299818697188882434235081884988833959621152099282405447183739896620829054129540029982456113129742463091048546467806548623949186385382732877675315759797123032036516863882682074718148361540373704414721355849611304515426422527403302492333857544287542954306665203449305445111613438064244535193551580019795748409211191656893915850228233072695305973249375840732296356279948548512799772786744322405080013025700377185572001970370743018126984499753718955651325423890546862707201154120670578345177194727514036921768012171961679081568717945354563486697823352296554259353218156760399071491609580602588354792046808517914220755967875545493564345270031856055778538227594651615147871612318818927838801220604747054980919301855909354493286040730821200123226629089169098246235983630600303373445967021103246958103219934492439587723073767939852034740212043723179843896452914307048428267661066597492292362128451346562373381784554112196889687579835571222059830501519566003839184233421662666664439938537599765383698964240195084578260105312353081227512153706533178492127829561161633225833596025554490013917630538788813291858923762947787063670097103263642954005574018052058506816200715162859724054884097332276361042467326323286312791662082547882959385942000518796649537743210692207676259565169060433165219620258869935144007372765025308136847730771347315363655911797165927147943627858606809185550083017255234838278522025282871103103096261444998367871133663162969566133726757953218066179033577122631223251391104249768792802330963951928834586288410890635102660760196166572760094862046846040586177156226102583099495799460609462241692230487694931854512092472010634301928999212753877644637805685819642530056803432102211773430109400802252067935854245291795974163509486970373543438128011608451337910111517815346705112459983528184845896353088658624791814069796401308105313303603735932120307440244044667242358062033401810827479931505094479945521419581119512643577231912553153247557995123233145629286767827050864354205977610075773285929039263951906710453283331809894699472357801458001254929858434133462405086944020772136855390385017039449363029936537860928002134145166533697022213411907498924536517460682164897781433156663816676012951348604752243032404965989008355847189821731011371370603746456371955185316883450113896960623616342326409987202313982149484225120503898614431448284875082856460930722359950824068589343359523018534397166761434379843283745994617742797123168733685192072485943962589750097917603859569256431421030012695257681597506806262124684478963229968770730761460095161183506033761527370067621677079295619558478608810013711666195014095520657071785302625709066024411290877633562183451316125768359997662395382584119914886977375304034060016447860992951254545674384503577753223619159028896705814377174524015344264355513549002260333640829904032247321661793307440804036203139764456659553853673586185587086861758188468970578859304438078374747943783814722832866288663159205552815463140342043658790928475675433537147081469961888991435241560642618437528960765245305317677619830105039604133564185540312502720126264226627465308218147605320528098183164234778922747529588795788897903988377631469878918784715143342065213055945318215939090554746040829360841475881908684546993912901608557346477594988192270943542300813722550122293063455818900448982860481523022818535631427862472310159748442868230177901850549076435800312365754846547139170541236516703824941694180123825605282460280967669696600677287330780687661724035069957749023919748585527716070164233718782965938344458344193990799832084130805805302730491496774314592399948082082530870268081222967259440744169086885705461617110742240776932535944597339756993083518043998663251317576093171756475134543301390176800576832980251182646)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [348928272010818129802198241841128772097,40242836246231324307301269463536131,11330096293040006539402480719477573655202959880,3248480404358008888690196353547,88431287059663199562113333663126607758584455467532,19148842992262549350840910433325589,307098446130092363118580249,353583896776798888393265819896591225371,26530045435023261973509337843339804,52093929536524157817376,244588336937369965121498335071832543782,26449272401930184010181749831209511,446104400660633770826764842,2765985240045132897769147393483157471629875,3836087548218650282393803440915119821295817269,25962128096455789640779783964758583,285803329829580036330057194135986016825,269415772397458143863466829732639541073837354066743869,36348583901434321181318742463746623,200727545634048443732645679314963468867,186112527843532962585957180180877546056,134472423808343525672186717381100637300792832266830,539746387497260025930386816404320520631783422925687570998591853138,186112527843532957715656388578424132179,4437078158896686718790319641176,140320928030247648842341977866093981644162179273305,1287202962679106736687261877917840783126101621098418782,1524633828094222029504456422040707677819488,3644650234838872628229469377126,25962752089563983933305310782460520,186112527843532957715476266583561867884,186112527932696081914186200070786126450,5427436234807343818367428924019,289786957275600183955413381805773591158,36348613611995264102518327780741751,4437086614293820233901189403257,354245183993957794326849152608494523003,180789044280397931634582743388680098429,22124680539817591831485038769703506774580433536,25962752079892577412450068075025025,36348583891762914624417102766183045,2983764622806425916699480968589982935487113,40891873368057206742191543141798540,30506011840789337598627078824825487,353583896776796470836774495817057768081,212690515951494842859830994535776785042,289791500574969112473224703885473125012,354245183993957793293813470082250150556,28558900489821015504066916299674271,28558593473437275036170014327575201,34401432955729326045929121403638441,285799435458380911610000852155811402413,25962752021862366931282220647486129,40891873363220765539929073771057842,4437082995780556760637812773556,180789044280474099126541025832138445493,1524633828094222029504604518406456083157687,36347989616469661018706706166715064,29857420400348812579478538015904441,22068687851210498055109441380160188,40891804034951787901631408023179965,40891873363218994166107038874833598,26286993318060046896767398479762112,180786690877146625427060645504041390785,4991683760158820860555331113676,200732819238886146457214738907034751693,904040344814216246511890287541567807235314452946588366,29856974723800044570442618959860431,4912455596463658604682418623186,3169272790188170816862733472468,212690516020814649356425727430185980629,25962603507745050016945417319387862,351586728002387961548005855961689461464,281815889647099267244372945263656178396,265862475835275876673440246468148990689,289792231296310772607553017854593471202,4912451970867007552095396336358,30505942510100885079679265815663335,34400779250852148744550652301316840,35374939035030261663501588951110377,285803573386873259675482277098955412205,75533493619479253990478834545746215200881747066923978184168175,35537218121317955232211248051065585,3486193907448872446047034544883,351586728002387962581041538487933833973,25962128094038233131441306458690296,3248491284690277327364642050810,3005542694289365972313261200399108604367614,2814873565942712498890772699196012143678214,36348613616830967290882857672151817,265862476172035466043487901105787507478,4536115777825355249546074100503,54455112777958980424472,37159692092101738334143883918807833,19148456740462739592814643741037338,21905774882800077508576728058008348,32291319492581300620417374741435165,23853123972658047144816119916892958,36835133924361464071286379633546015,36672854840491326993900825301062432,4437086614293694133112160031522,4437010451524300507314308256549,4437086614293658086721343984422,4437082994599965161911707767593,36672854840491326993900826643239722,5159836853209985630387390550827,186112527843532957715494280982608614188,186112527843532957715494280982071350061,186112527843532952992695430557966013230,186112527843532957715440237787079775023,29856974723800044120025480812860208,32453915507237153225034192329904945,5506652307472990087516710376242,36348613544293942230364024766206772,4991680133381109799695511458613,92815791955315706860669404624393701683093110199095,281815159094115033715935707226313069368,29856905399158139304706844298482489,3486193907448782354261667222330,34401432943640363051731204000977724,20609315157187943182251753499005757,29856905399157844589160423312757566,281816538684205374286563181407927276351,19983776343617473274591194992452153018038883136,20609364711065997166155464150291265,92815524346369336078700886024534292327392979391298,35374988619123491063346348387078979,1524633828094221985981060880573403872105284,265862476172011286936547585587996529477,22068687872975737888951016173572934,180786690877146625427060645501893743431,760341120799236457325202049467025807126419798990197577,88431287059663199561875624992787363496953995432778,204621648525601571337586618223614160771671452455756,13535766957514602855769062437009804349670360741837576999757,5715926698199603072784978719195170321593817071703854685060356520547150,1676260544721728074391595157167801099542558120644514639,904032306555553959086863776766251526758219632680899408,447606166683197760683615782468577704922341420401486074406953390929,528338069369770433664979794,43893452080509369971880380652950355,44867007741484650152229848714679124,44866938387828230500183354170774357,44867176101329992963947234995573590,44461359499843887198057044671304535,10794834846150292915268020629002363706244436824,10691898220659393054867096208283352070195634029800959120218,1524633828094221985981061042702988578689883,2373971973440353332822661843203198518170461,26611551472500956498200064340235102,200727545039833596032168960623320175455,30506011840789337598651277476893537,307104498373771494882153317,1524633828094222029504603941899517848359784,281815159450642974103518793608595772265,40242836246231324613532849448194923,30506011840787713942842038577435500,307102727558389216710103917,1524633828094222029502390548783458574144369,1595404420911676969007388216165292910117578776242131826,22658951087114505005183934299730585611368010612,307098004867506436405859189,289786876145961771415217476801295684470,244591987919657471765518364900140159863,244591987919657472651088220817162933112,307092691088311704374088569,40242806545342526425350395924059002,307098594983146421737624443,2896563935017990779398043879188531699061628,307100366086913007689274238,307102727270154442511881087,307100366303112178082124672,307099775971259828217975681,307104498373784689021686658,307104498373648349579842435,307104498445846681106125700,307100366303098983942591365,307100366086776668247430022,307102727774482833986687879,307104498661913910103643016,307102727270018103070036873,307099480607159876518810508,307101841790401311341417357,307092691016236518150116238,307092691304484486487872399,307102137334557287205180306,307102137442643678262072211,307100956454758970200298388,329669152269852600904850143745189221269,2177975979803427210865569337747048438961048,22658951087114504955680839838150750165499515806,2765983910817117268329599006778159102563231,2177975977045039327525606200921858780468128,92816639350944872500726736300870946881951825793953,2177975977045039327527820152583231652762531,329669314657878821866795643338291024804,2700651025677343301486909396623889470460837,2700651025677343308737807983165050343265190,168831104307700759727837183830066074535,12132988410529487845262913324741374078703899560,22658951087114504955666332728315374615403041706,307072276311779123620624001679806043053,329669314657878817292039203427992343470,2613538739745701888620247702460087010726832,2765983910817067765235137426942713234068402,36348613582981044305644446177334195,281815159004974887521045105129060307893,180786691213895330036846605238414873527,1481004571746467187767210688394810408145848,4437010450491282843585693619129,21905774922697433659117078279459770,2700649695394573055267944451334757364929467,1595471651057511637145781069908116348316134054427726780,112696927563743277981301111087698154523035743742549592783459261,3169272794910591327533938545599,2700651025677343301479678218842227146625985,4912451969686127687807693788099,29856974723800044570458016686969796,1481023845552534834158399017957915971818437,40242806535669791468611287131788230,2700651025677343301484400639429864971441095,2765983910817117282834937954722633082082249,1524633828094221989607838339421689442702283,6228819238102832830536411898198665575206750208203872375756,156867321842132405853503949265734341582,168829806045311986642802978378218902479,20609265639590651898085404767032272,20609265654098647177176492921983953,20609265654097761733460954863506386,20609265654098647285262883978875859,168830211802448826729405326532506194900,20609265645636166547960479755932629,168831104238376108968440537444916794326,168829806045304732054867622475435774935,168832483491746767561028375376466154456,168832483432325647298643600667748733913,168831023108737704692656118664849134554,20609265654098499603223903245571035,1370957967805201417163056900149885376535218642663904220,168832483372903314863812265352091800541,168831104238376118413894083522633012190,175391526543324977234647383016854842881073394095071,1652373762496300762255342110901524405543427856209941473,165161015038453842420141675051180062746562504561637,90798228268979008627375988634991347154429236909103140266480615,3451291178963105008953861608943915349178650049821792135758146115638257,110282352079558660798148320070601124607288627444309111663399923,38944762012252443229207136328717300,40323946049792628973314624213423094,168831104238376111624879770450149118968,92810431747909351369379932154210136616908983093392841256604665,134831242885678232200258677393407290520521557513215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3866310022128758897481966290325152652372402416089979197597900085049082926102166510756756242073583225785525595527171047754506134938022591415415002754704709307149610767699175538664946482126529366214811181043670943926933886486597193206483535357037546394743895365669663845212092865968524684328562857427225833230440967077844708391280462817786245035754652137788764322411875387036095137680058325708306166828857535199139779318409955944614585742761002653057750932654169014341105138997918060285880707610554757009311967038879450566221508753291108940551272025525378871484217109157796466168687205815806246624675014239192010235693155573759202019717758308010387154921133820979098644097924313600269680892769506039878303494092811798513671563111994398520290812769091488230320426679882484502330816115899673799528857297900067335006856743461844000656302910390794675320894054657158121245052763975595021670344049334720101434618428544960988916355442944941793394924280474121719542921356126019424231131210761759927237821380715642112215800448223197084229494387609235914263519731074263926188583970596210565919300841514735487732238240364387134150605839240253235616863752834082827572644472257963816265191348892172431559510177621815439784428519419209958185508064341306280550168325075689381029342362423635014381899255824002274804487114630422756163972363934885905471196632625205281911183383973913860946525288427655013738561622199151618572427805029267909816305033187048691963866697728977576921373819006332515118215722607924861795375035407696777328763126439501644232960348135125811760588359973710244233949861485889933426838436614428587322892463956521455693899116775516889226609675759296625734199568035757892553826466980911797937445814377531529854866852040136613813704467333030539656818943009443001242978190362495158513384255195405762389368360871706945420478310588809004544120317366586354890409745034578151463487268659563626865995570982091263661239117005016481948945212256145763185610010613142585631583409506305629662942220027028585083234385224156982217257129696999031432796301967879880809223669992822610690834381656915565158227136019042042835343392689926044984566526919444180584134128939210569433092637708673727204736056462651080041884695403467985047653816618163382513630255242286050983062617587758234177946997733994038667718000122704133992120115379101459108982393814646125776940001665628868306167611964573392067042286343828340975696374339532489345955309087373766213729012864908236106934638876372707085933141839044853654063251780301149433607365569187302252545097953505558147140467450152122420739439885340511079310258695050021695932305595848295398338507341415507476757688202492208653461606676988497204675706519068277935559791429602388410881767133032842644874772282614054705748094999191549188568272806745718209445771962655434535560829534989189673809802158107481929166337017778190258465841762041989258763350936735520967707321727779042707686997131989133031981118757582128291929357660475330882610665864796433228672755082561509731373717808917111617663169666136302782154464047550211297418188845368283531355840739707320523829048818217780466895385761495422900470250629868262688579313606031298112589620218232666337164789776502085526519387069260001420770477213164200406593384407953379475554565691431610363659654592584691334187003550134339763838308003522431792302621287380108606465796143749694874563328769953180839231007862481390063082853788050964837077908782568670450066739520971992057015773761908296153861873694172151695442902329660036836230536326476576023086341420052481741987283612376201858689679087087448417822949106506652865085072054906402320279606902509933358736973002020241868269611131263077296207135789436795678410033166183459942231779737074285808819505497165865561225749335236873383041614226365177521053157204453015877299104462154431260399377131662918861953590682286795609032475912851386852576278842675583617231814782128342701626804243004082463264384557673020280987579365931779171359059256667001374304637303740714796276243969561537693600726807263935332548657047125203429211617237829493861639003009429838914351073920785639639400087500963300531058162618868661623354832795796460933809914390731998676151909938025271842670347843491978252559475926691154985263668698814424305044046874)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [16458891953818143569227199245614054489710498816,111889290099878255993864241096969106312533151202502296229811201,40242836246231324793692236832838666,1676351158447707021379429871965142916111817388424500249,1383053771122908542917751762244712368837661,22658951087114504717981844152504693707036300318,5546274849882225553863759467555,24086187878816397304644854518898298580720030770,24989711411647997950219589423764533,3424311485036062981489887864416223600185320218293290513146367787275318,1383044461334175625371546942598582872085661,34400878286054996354726196572099743,8478221256761328122884514912120279950897233424791449592515356010859051825473021077732814273746082,2308629782568823608051042648757317378774179,1383058424394796122671637311369066266924205,92816594700449826188394263880296074242195991336113,1393965405687933247717782063706294398096572,568963797081648123659674008650963488816002143032272467077828998256287798202118493952374292330532923610329,1524633828094222029504456403975729754412250,63734749180279536707833357720512706574442535504092771763888447961725492016031296682430989606820841572000119133448,3142363934093235333625398178811207540350902567516775095411364676413887413681919388,568963797248530267937568693914911759332306024472987111032943617450435797997214914000582835382144936809908,11419364614029941524328427090726608013273470391,2314090256855236406133136464429083542296005,568963797248530267937872339688081347439962162749240292579082105792408081410218682687415625700195682063866,85173994192845254691601868512834018194771276123542398786868735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 154952625654988882406975774045871023230235885551962576225111237169514808346471939145574860816482140066667530959471325719416520400548145746580124071717267382806602202256582630033578179217174326758142552706886018174791720259346118531147927045662631633542006949733029345132125950398803759693958542845712574041203275957946327963278864503955543270593980053257888970948216749555953237885485377447321635053948980082409979604440941065284121940870959451773163148975639913165897105304404344662354880950042375466304423124170995918593579964467976034065169826772713925227167567153225783112226925057832005925172044477352141799188346207444188641560836324174750100412427124916598903992855448973993583980286462973435722117461906957491315419926190384431037554781750003606634927028417125975643899962991494744978972919931745656695314960393683490737649581218601555692448460229982996008606724945323445434511554187118231473803214919856890677274643687433531952711481366477254238106502296068217973124841401484306331953349674190690796742176606958332650409688755044130598392350290672425018065948760474836431679150365605865550654059416136042968504824627307287712147879096847483247681969161388951266282887173593434427512918961098944015653963340293506155013067960473101703760741423203611533145937803631532126339082496110319777890487778343703289915236287137874212080408318360592693043494719051244586891164472422005748621129369591000763475246118847337889137451145046167597225651242660658500570778094590414876726479121577287982749761855299966813889290198189820544612566059521473639113751671161779674341480302184624963010760407741136771270513805598430371369483739224859520439956189275077152094702463180972583848187735073233838852562734364475217887944242842551301372294961255167541041363299570676834205178722206498560298456128758418135374967640927842144199362980705969001492358668645098782924979990874636845712040757200252784900648053420461890251415976776982540405060125436859652906545870809511665957234838410852042428664974581486465533694447292474457998313280239145357030113330825135602129147715325406426508621183202664048501810325972000217265774336991252480416561081466945644962030233746294924887480102492176575195894105705112340029586512476718455800225482465483903863687839082621176144807312846037423648058139873206247606103861024189042396072073397699643135900675411290152782443221384388464566902547499775554056449486574647535664355845527519094774464896062659623061666588501509774569771203626024594613961979838800067193056404299220856459694330439059029966108101030422544047600872915709156400337179657611862593112229102264120831542083674952364831392957964290935558760476394464432462686224368231960926147724197356446447627072444300948907639129263551805790878745210619359793511706516371811298561997224807422512487916782370371972389547627118553189970895767512556205709098846972808424532992418837351331551604067979784004758605289119790352806861659864519500626414190743191815824)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20609265654098498594386786967000597,186112527843532962585993213375943022102,190364379786527528689797573576860951731489330009627,45600675622578395649584,1383057094192898005207434021762363069699634,3248480404210434936088977512084,20609394405902195605414496171595426,11330014615965239826388342536995014070739834533,20609315177740862779378760917063336,20608968437255940721986828655662763,168826560067401887800608888268405085869,310731423478434250561689262,20771703216049016381285228809164467,15421727933437339824051155698873901368696575157881801179837502956015221096209254323897,310731423982984743922177722,2700649696368217847928561936258042662622909,2765985240126282305739564837018729043072704,20608829785552950962052494952797890,231295732262874978063462175850573240003,5476950207681667727348360910537,44461359549411616743750903688959691,329669314657878820981351927800232548044,329669152269845343660619731597900781263,3723878398533656487157964773075,134472423808343525672186717381100619281996276274901,421300193161427284101112273564947510065047890472463797517941675735,307089591692989752648963800,581530805432814117352052441,329669152349084389163555709875080533723,168829806035401209379257223653344319197,4421878881678366561323925612962742702193758389076683844097415449941727,307095494705147545383900896,87787542241,128627755303740464926386303138740735911641366763236,2911754666534079754208972740333,22554980417666104367175560438421230,87584989752488668911513277057795834258505301707086080332011247,92815524346369336322367099837744558400099034535664,20609434019986847785215778357647090,289788985546274739647263435732494718708,3228691499240032483407235749625,1677031139817756985902503183017230333515549,111089989519484288151774051636416910702092663722017216187864866,4912451969686253803995791791907,40242836260739172444785331632641829,3169243775968500065764688533291,25962752060549764190503218990454592,6752628889271852047923676932425226878424117011493235516159790043036267244146378103549310386269704777623508806,40891804034950016707948960175265609,25963197756447100751516811624716108,40891873363218994328236625460172624,289786876145964189709578563828674336593,26611551471292030678585439728965460,353584464723875827563219691251489118037,17841979203952962171089765998240097505706284887,281816538654496022417107622021683222360,204715715834739065411480228216118581083,244591987919657471765212089342911485790,29856905399157844463046439606851424,25963197756440607335449089484527460,289791501119667565757524826864502839141,310731423766811961808787302,19447632882838534075670616261987366379078686567,3367464108536527704703445374826,16415090826825213277939922969126644033258297196,30505942512520064722319259318622062,34401432941222511394496344577283954,307095643360067401065305974,337644520323760029755662765191688755063,307102727774482833988261753,38944762031595994302880543442179962,2700649696043699331752591019693786949097340,212690516020800142246590349681066219390,137397835563495413690529726641508246329484428121985,19358429906701496672595793592696779321760388994,3169263123504034410500541159299,310731423910927149884643204,20609156658546378121768487516018565,2765985240126193174057769307307064041019275,168830211693496802726498384847711901580,310731423478581585657075597,281811183622982011441178769421579327374,307102136325647616044308367,2765983909843323922866038163652962028263313,186112527843532957273078740564329404306,307103908510236331661465491,307100366302907668382488468,1595389806252153703421801825166832420255186735115376533,307099775862982121600980886,15421794621534581064428168995246966918548794561698230458493525411134078848704551425943,1481077686832242582297137764856648096290712,265866208472098048201201292958958622617,265866208145281879158458834663489673114,11330079951509727899125894320906227926481967004,180795615781165135399702148816849508253,3169272790188116745079097399198,180795615781165130528878979239771379615,265866208145285501951060677256630769569,265866208145285504607427861463918188450,180795615781165125806224226411555854243,1481077684479304749297151660751038913451940,265866207828353509080889492815659669413,2177975977126485881012253902192330083407782,2177975977126485878593811967150514005088167,180795615781165130381305026650094966696,180795615781165133038194654805926057897,1481077684479304748087340397420871680825258,2177975977126485902772918997538023001298859,1481077684479304748087340397420871680399276,1481077684479304789194360003107633001404333,180795615781165129495861311112573491118,1481077684479304748083651012548743569512367,2177975978505382722511054544020046353012656,17841979204620172317440510586376062530946078641,1366734840804053956537292051786639048021938,35374939041074595559646182563780531,1481077684479304749292576597932206823937972,40242836246231177039593454716753845,1104567138421423751469685264210589217071201254132258742,1481077684479304769848891062580691320903607,11329464629925234794331211850185091446994999224,3479275619725248328994404160306048305324988345,3479275611749555806009808925782865945187948474,7405832684533175538882265945816686519834525406558329182139,10544766676114587078988863859841422913843910680896625711036,7405832684533175538882265945806796299917903458316996319165,389035874895796473886905487513401546084599933658043460034093160820361828636608,1882536958038610293901199019560120004075663102628463056456349723411993841169242049,51022130874357525932324882877979783748985337779916458292104632157094549442,2608810272578527027584263306826887319901186152956356862235609806636865549867521988,3424326283125781490077863446323161294494344791896768019672839951062982,418004362619582039682807994919200539140098309342470826775886043079,112496354532402129203304231190930091179697918961329848215574472,2015938483476255840686787002671927685773609157018418320343809568476530622177843145,2177975977126178853743753803146270494693323,15421794621538114893373914949044872620374247845291758455678243974360226476334361188300,281816538674301853677060103835632277453,307103908510306700405643214,2765985240126242691659340722518060005988303,310731423911032703000909776,3624972551191538765811946035153,30506011840787271275027462660724691,1644360049453124426242705349376807510808532,15421794621538114893373914949044872620374247845291758455678243974360226476334361188310,310731423766882330552965079,2700649695394573055270453172491188753536984,1595471651815824086181754016966977393485680878293194713,329669152269845346316914787842407667674,15421794621538114893373914949044872620374247845291758455678243974360226476334361188315,168832483491728631902900840635152930780,20771703161649864030567636884461533,20609434039329218375412041507608542,20771703161649863904442656183228383,170161792300233267548738952978619111392,170161792300227222624510989049486317537,20771703161648830886778927568590818,154930592921679102282676794136247977344605460109283,170161792300232058770637412725340182500,170161792854836449482557498496041031653,168832483729413119445693853415784781798,20608839766453373506935746203686887,20771703161648535594745362510714856,20609394425247961351347231468230633,170161792854836450515701271814878468074,168832483650184956931555621013343377387,20609434049000624734161895207933932,170161792894450531034783500685308532717,20609434039329218357397642998126574,170161792617151961939710433719761180655,20608839757990892805670935092729840,168827615337079103079293005473261754353,168832158973174973033452199710103115762,12163153803728908424166984909817487608299441438798980061171,168827615346981413287110760334247270388,20609156682730503315163572961482741,20609156682731536332827301576120310,170161792854836450810939244587658450935,168831509936067656179944581402413963256,44461527909256959555468289969854457,281815159004974888111431009471082797051,1524633828094222029504604302233673968818173,33575422729468860292982182682408978699645175695324687324230421581102335536656573405183]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1267231002068276304135902095735622067939792980511422931979900556043165428671528013406511358421707402702926027510686299026545630530813937415314812777968760508513421026922773917065537116253209322106111440167915667397043798362718667977918388338985897273591170838660281636521898307479147652747947972483252027825867569236810172273045721274470366463662568839952893424328043091829049634800262914257486100867150409379259028158792868221474685931611629678483059056264299999011063121158521019246958250273415275014602817124731149531209921198428668201333730899182927300928276840551755422874160290575041393676694178640299710632724242327575802953038638611557541944263926870938018493902313509082163278298328724969298088526114983769628264359471965016027267819235126134957832644397425974968452635354455030310930850574652223389065410784702638058093062161517574866780137048280963016646695978429734875528108743554063482601753143663974634316763377866086306247587460820573220386428379330194899281666471311287209186532373966856762279547821939778312539135439416438995018621406759888959415029902218469358696962194775249849716462419915564926921244284970871055722736415437489816124157275770019028448173454830621415707510388295634961700126371915683965363663193838452254191952727970537383589281413821635645165669056419247505659697741973286016189390306461510908754130961322891762083739205252272650564013865053989647562942895113318362672393989809253563310446682385481093852616895594124353770570504504521025978031459154886344293970752584701285493504558815041296094005490216118482188058647650619409505506329703410595321953181603795930126680459134387494093583201244589244889196885937234650091488568912017779279597789960619855655031580082924765563402800269754369391313026626412070705848023848187619751056879889415545055753598129980738795751254555699740374229797794529725268999827004775492219929092861553918124212704884462343757506056697806940324017330879501896638416148026063746176544854201486976093641044196383685548157296242187476199279591196138705296277246684009330897882665529309993355202367210563850757506876166300514934006442972858900762080682822642444678713201064778064265444325536601351339024865106854896834491639031094134930463322898607190402415025347498159480467529842945945224025844899436121494686796795266674547200797483578469128492045142257928726013766169435522413369056889003666562308407442922371662354449995697269862385661132928418119936300607372855105589856890589770068988276282462914685110928090949682785499096540609070992681221394747550643866646419070595044144143702761709804844832152422383063856667662717634790843585198647210226757893318709590549537776859081881136056529019552749965112118678832697736065327345995071098258909168809419651967618033899191436130584930740092220044297905583561682475492799069716185356875476447897638546379022381586820088591456625071895011682395353235189293316247157867974913466892961866680948105992052196612682526003195198704013511841813739088767554810949825907404467904636302091912807645292781858861984649472836814006148585233931106111583564249797265005631858227862746232224838322549430514545744693428513204840173118379965322116824817806757878898806065789400122144353401991570690482899834826902973324920371365077113997071500739695458242463339795966475256534181867042056243974033912003082814432447191451098770346759956252232436134327403061235595534270459483807864248967518423115350906975607567869520577021325425941401615175514215249239972117837044612637120273255235761213167142000440336572870926926527173003747477487758568978585808546049976672652021558336989633051800419479473776002582169765432044213877011558783227879126571467702946371661954829533007090105053513913127788489835428850013300997398008287450127489594833405751277443907765927293401642720751925295797567703757452678412810426426685378345036506248542870371131450707353469085188103594248558691405376047274806812)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28051946200501361650948088779684290164467289399751244805345704636557170700,20609394367216570152444676750055445,20608176118145094686557534516844569,4536115777825301100790985234458,29856905399157844589162622336014364,19179936792280429835188870159182209774727370782,281811183622982011441178789212788627487,307095052920141854283798562,200727545039833596032168967220389943331,307103317637965220652390436,168822341306391234731139029692861913132,307089591692936976090044461,168824288417713192375265654303674603568,6228813244119153518723571763990166960690552828405149964337,20608195960244572039480577746802738,168830211544929491345733783996891797555,168825992159932977289641647120147552308,310731423910997518628821045,307103908510372671103309878,307103317926195596804102199,307103318178397175936849976,20608176126610970003109259564554297,20608176126610970003109259027683386,307099775971068512657872955,307100366302975838641854524,307099774854175805069989949,337644682632591943587376195696091600958,20609315139055679273643163684575295,307103908510341884777732160,307103318178467544681027649,307104203622125908134860866,307104203621991767179368515,20608176126610970003109259566520388,20608176126610969877001872391542854,168822178918339627212551459005925431367,20608176147164036831886691772700744,337644520244546377302857073484476848202,159315008614364776814984670153079013907062977075275,346284501078109287776368517517138794572,356918325044291887705864444377319970894,354259869052722055960056830256759281743,346284501078012560722633987895077214288,334986064332213172323515015379359242321,2765985240126193188564879142682614137493586,92815211912677425471754197594279366845422337661011,307104202613185450648377428,22658951087114342696417313383865929538234882133,6228439048541149770619054581268643792586766318427955107927,20608176126610969985094860518201433,2896652329409956463497373729284106960836698,307104203621991767179368539,2902096847280285339062069531418030317344860,168829724915679613270423971034602805341,168831509619144126085694642133030279262,168822341306391234731265126079012575327,168822341306381563324744270836305139808,417983469384161331827163818248659769125278959766118134286848727138,2744207168643302669896222012348595135453284,1383022527611862213554841766076227941046373,2896652329409956463497078617407724090103910,168829238127932307132125065173004589159,2902096847280285339061036495735504072972393,20608176147159314411360626599270507,20608176137491302253533534963898476,2613538739745424579162850989144065534466158,2880318775797345277400413556542397151811696,20609315139055531699690574008162417,168822178442925920395665954895064504434,307104203477876579103512691,1652315302430970900228432941470400241123204817993209972,1559526750019393195851834950636048182742323980616702070,20608176126610822411142259299358839,310731422901973498258266232,421300193112315583391908286647652470973123452236793068291853523065,24978217692742880709560861896903224928812013690,337644682632554458769553936689547057275,92810974226566793820768011846666573115059318397052,20609156686355804385855452085622910,168825992159932983782949604261438167170,92810974183005333942904753695566376666061112187011,13069882280005967231226294106265034761946449658709952010373,2896652329410025792974539155303868258130054,168822178829195857339759532716293625991,2858540704314405215737724545984237741906057,168825992159932977289533536539297978506,20608176147159314357288842963196043,1383022527774170988642813322738552854780044,92810974182997358250381769100331853483700975147149,20608176137492630274954264406956174,134469480354989264849992462800230684480520267274383,168822341306362220511522323987220568208,13535760970107591398607031988624113805542737071809115854994,1595444614258633489218179881882903507541517800268994707,92810974406265794755038829036970330490625853593748,20608879303152013457997061953951894,19447632886161604065132905944246884029779548311,760307502113160066226156353838544343637126606863046810,51026437925186477453676811550902594993042069557931254520846493,418008579483127623300520440224994058183000633818698940027070683295,168831509619151379788204296896264411298,307089591692936967499585699,170161792854836450368127321424225310886,1393965402523461407739550453620329459521706,20609394425247961189200049207187627,134469480354989264200866245561213436621933379360945,20609156682730503170982401571428530,318456296432045259344935449052938759519124610990533406919774759222530589956279,20608988302327370299265200561854649,20608988302330026666449407849273530,20608354416567091306466213428992188,168823639380556304545369207983657195709,20608671370334500128080759590754494,20608988302327813021100954394007744,20609315114873620439880902889707713,20608988298704577697422607420758210,20608988302327813021100954393811139,168828751033161360008713358542227151045,47489730792618483418927881096530847956445424791494684233143709978522425542,1287149617869344158730747443417818975713180768883185863,168828832479712428214479587197451770056,20608354416571666387266451968104649,904025729798185970027545012624413100883680421271050444,168828832479736607321509974706447980749,168823639380555094734105877816424143054,1383022528828856267482584420665419450554575,168823639380596201753711564577745148112,20608354416570780943550914446629073,1382991287021581873314665166696605901134034,51026070266955068987073867672379911399624577623473592547416276,168830211376556345457056456729799694549,1383045795673804211935968257373326161746134,1383045128463657861191380121408300921952471,760274131601709990162997885070932859712667478692836526138924996824,38874059575329553734849660253486495148488518802949689029521048219062212825,168823639380556299970306389151567681755,20608354416576684784388618722646236,168828832172687578156315582953941375197,6188005505069348133647964866851610530545638556020283737871298080282848,168831509450770976507632442739706566883,51026438095824105625448861354554719879647861308831007867017448,168822178918348094415889457843326425325,168830211544925864125480991760951679214,11329720558159832536891078458648250420499290352,5716005686837262433971975089512894176533363636137919216295926349371634,1383022527611782966049514387904567601567988,28558900489820572638091769029826806,2613538739745583046377067592705507003406583,168822178670731069682811505144569764088,38182514099434170752686045650325266371652085239902719810439686720030621782846037148007863776161909668571139643650,51026070266955068987073867672379911399624577623473594695194883,20609265654088610887256146398320900,20608176147166398015112732627441925,307098003750571934491220230,56249648849547433526571354017066762684203940839603069534804232,1383045128463657861193446859416060966738185,73925378615660127528759619792002193529455847351749177464068362,168826154864891199238668045544936478988,11329736910988792758042915856438508949569050894,383589347679646330526969758559354439318084574458688607739893121267617525668114,3231292257081300747643478861066955457233595667088692609357996073025605274602969369,168829724915638504922364432193813879066,124238969236732075198467985150573839489975974500636,168827534138103948896965588483840973087,901787523482329777652721008407685687136652964598491604703297509666,4991675295168767875983320193315,168823639380576856432200868437105580327,5397725662351834653604645378345,186112527843532955501884992137462421808,2744207168643302669898730823649586837330225,126335341539639331476407722925142299094683516652115117740390169992116484057434180630452620,418008179416064512005685572977895672675475508904010278805094635917,11330090806646666723923756874959928113936996750,760274131675269776124649911155910727638004873588576016690848209298,901787523482329777652721008407685687136652964598329464108174121363,20771703219685387786538046751447444,20609315193465016064791218317367701,20609315193464424705992795663767958,20771703219685386651492388765571479,170161792775655441568512045376944347544,170161792775662692467098586537817151897,157122756103915931353818817288760485625712011024794,20771703219680811895052478466890139,20771703219684059116484613705243036,20771703219684501207776850707093917,170161792775655438912126846771149019550,170161792775659068346529342227950279071,168831510005409225112287912676227422624,168831509757804289637406011715242826145,20609315186209836770636892882213282,168831510005430987990704316838139795875,20609315186207328373792411223988644,170161792775646976431425581960038062501,307092986236221281773492646,418005165598106810280718848308912952691555952192815127232418159015,418008579973619004291433588456658220266433387301083663969300158913,168828832341063137468548773884551535044,1882543289093287724972249467223615649329630070530687601293692742099652879689849302,69453588510936909328862009443196560518659800092810030428297352442401849364015510254937701873062517247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2464843149677995792651511989614990070745014845124001971829950887532489904051333878989319310821446901294765604699108234533037934211048475058244786368421448629377748412833132020116238405812745507115435000245867918155964800668471126742220271267072186824529134270777093529613215437536727729393986675545093265658193271967473041982497874861851520574653086424466977198642068833462336877862616458893193398635515101431529625017756521655731780301999349771691005017728545908314325664193077125649706971309762517950020036161641678083697685771936588416485169864540411728222036472066560484718749640643926036839563153674183594873368529452083761702330894070608113535157445729766037074904501443327683984307156282906041749102274474845735036173147450011372861843927247263181255539318294440959964303813664871498673152892995362027088836051221825629304459877180149859270748821644418406899102349975496279085038910428376465795791981559242410230420043049842477810655089915676500511615992735771268294137657706662913022984295612462205384916607308308519187608914150288939562803870109648273997058217045213387293244674497203016587655739379423293193425463624862966160308157434276285634432526333742045665167755309107301076773036842035514548412862212891636245964425441060011859509775399115743354818408948514543183604445054771178382093641379926521329428541921508760780636432210706335818306991668164879672771317593408834807385127195825675505116474929948109356627800303836548773099139006001398924067537580399684697722077321214922716983376125328131600293282851817787878081568248822605476033182846786048460366441867156058092150055126115669701776219469493820258647474815597918030990546628863105258139849188858231888544532436130996961392547640408573051580275144984062513816001758822631920753952969762859745693650754700759616566123863894920229513160533833515829575354424295770992120934536087249883717624997118485373860147575271950563093270014292266178624025128139912724947896600747845780822702658962226090109018154899762017117583281428125700270205824598126941510843625962826044907075638136816011206383469050070803738615629246703014466902477736493597902278891537736494006369705746582494893931232995275335579336680913363629470795484547313716493544707544111956834240111403310752860313477383842783085171811605522305259883599426944224038279495510104736040617186487560703380251173044806698958261528745503424461261635504861966572148276634969427140346889594875678124800696116800981395469306816420163971493761291064578592731986770102917122786368023420551466058394715341390521850301534766016495945329070613417234584977704015739187157229324284279551640556555588957130864586188799655273378231941907394593749741433661004992402056012159721217428479732485503030365357501612031404177954994981792805763618278789595328829100223644638468033992859186738247637485338066566013058368713729299271919302766463092433066532002003438921910239754332361573317855828792434188946105509182277618971099562994651968471859613533448333357864754649148539174695601270552586267740441023492544554963703933215804485419528816069295794101266149272912129184942769302048906765067575574331418590651069022520150625260777791014531090316898783400529815997780131422449292893992866855000541487921738850699366789480455659228563578714190970413780209918721728038645477912513525005249668349322148868594845200006399509980131081720620571895181062418025815081412043578959549016666972782317737087704959290076097749285586299203535791446653075312697014348266949691560278579766586345822392722562318447743953280042803171051643608162251015991265273267410504020229813232511589579531002311365098786565032635326932696912223078117723137898148876294716984026952460592045455172392961665343165206807225651654009427762824326187138398576625140103000753040612544472)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3424326293974109249936423735580446736427407888572455236330299509316282,1383003253805844084770537568009959049141003,126335341539611288079903406780562200001938999100549876893158377079356543576263989741591510,69453588510922484829982258874435790439194908813976831262021158707144660442447537112838458456986983412,20608651522178586121360400470973430,51428246199598425107749488962008291987444790310943132549422079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10216710465042624282135220920372507297505145129937437511339269036726830010657345497303415854143996241509474508791692348281801569170347783309396452978246622091787202481854304624001009556130351231354264359318733668176289699641881223132889042598274921434437162294832916513955154247623446967359542582270408437589627549177128280444113787785627821001851343285051687614278885241777507595104660889377046621227807153560395019445710691855284145930196646678515325367361332659504720217607911029618845702017942082473243654590780775157393782340294599323778607985029351360852814460582308400578602432555475358192665304644508617736359211591782531220348353967199777040078468926838138107936990244790373239321750659036788295259195512258591648708799356040602613505648585434195379889630911192321064967471387222272346267308972258857093593388918240401994605433571431866360959844430009163078323727383715757893739179290078657393690095836171208487718279566837197417126942446766839076965116755840558818089765479544490801985559689753672540327666731355866239402500621118812856743516459055729744691595269658555019948206304048291558631443514145596921280370981965977813851452265127607552398280340112040803319621105792682015441820786195892860729866893868330951703588691147473051307823509841076996408265898637173110059184454840659169605859491027121860663945766586622529487664105506827551263398384576852905910528873813836732820736714338218658756361570689850892615519624848368785214354982803811227042397076329029728256907696501990979597805458340184001601120766462518317285471258297578926256508656275888132880884730280531367074539761312530013042590367042912313127757829812306845954545524880384254701766052254078729507655191529289924927587963908801373929253552133234328590644854176216623778320649029672774920787238237891901456031457623259375894331914206139449766818101577025703068693134456084043544916900933421286144735598064265487976007849014113313463807653445440799848501284464980275710694647118577061011964732379131237348817826010766404572146898670600929399160892843780094945779250670207735989846449368962646456881156925734579339823547482334096894399448556928034967451525465591573088410552479940431583591731252743594941662829721135303032468955261858296723527060908188718693528668574423536150206395224278960610449457145122032336010894921946411863115434974207591740800413928436986509290342454027312466261974993685283850033244206600012196784242119314751289018860149486162753976404571154149359940574610606192211466184274850265038423012493699934546389103490841168171537600302765273271214803104460729612091292783732220914736078737137424192168172609812619702740154622529664582292475642198003627940053095857532795778243598240454394293731962932346875193721324470239132972187375088609640446453509)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588510922484829982258874435615191313647789175147963609230520758108760384215617276338757787819284,1383022529721302152701115321853727244033308,383589347423490641311792217289023061572938206919477279658284002490464282615073,20608978397602704917059054470700323,2744207168643302669898730985779173422669092,168830211376556345456876202777435741478,168831509450770975622008473249284332840,168831510005392297199262103921676983593,307100366086734873920675114,168831510005430982825489772055267515692,20609265654096875280908301063560493,20609394367218046000085551873400111,168823639380596201754216011719965547824,51026070266942644126766716308067411241365398476937360478313777,38874059623052399822379824327631300816852951428711986750974321538742983987,2744207168643302666269591605037541489515828,69453588596506843862403811239827526181534294636512816475061617700224322343700856963350770109923827094,3424124083916510068455326082746541992169981263658728116921968030171847584612621741,69453588596506843862403811239827526181534294636512816475061617698230236871976556505402592359750933975,10544329670682908706147159951318588246891424551708488375772,38182514110632894029661955333565036287987016421474474613726148016645831372895050897375072641865058784060834422255,69453588510922484829982258874435696079381573786737549926843808033015789864840708667604240788745199088,20175524112069350385668652195688293466790795004018508218374981701145298429038574608935362759306378177099993202774838906576743624641861362639671095178251782494662787338575416527863730170927282927695825419676047452717337597287935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1208818383082460646777910111981273834446199094399488543334428513825310934573897952394158021841382135177385860644051128377702379416149966022523044083276806636862619934419417159649471282707500052451431984837858662098037074549081937391056021660744231342795171028170277811952004471925019155711457345045916247445004219197758865907917076536712780020530182612767099421999063972890692550336826152913571434228914717828273264113205397440295168973735806310291920864331493954360698452942875737250714168055800746201372989005148990112346060850676002541478147827145892622955664670093771631024146614729912788505806672287904532643958795034650888804544299939610920007971496995855949873378183856813605442522951157274840377478116137642696146701187082234599207803193917639992252300657178996126673036638613423837121177221341110949416349922223415085372937255519736103745206206044800014551222004550705593954244391960939284909830956234877751400721372695244332529615559080006954250157761805884917977981513444647869580337118382209313552510759118603551364799921367763533660485765841708670315968879499150674788576529613639658761646368689658375829151552336070881976860790070267334918168017047568900222727872605788294451872886052779317978536469950539131505737060977893125071266918054106972102852085901075922196901404002666086401985185728718182344145094646023766609902294236228912658606742479359606276815426498175603994545951406625417891308857958291993524950641420849754010588083686489356768706285901268421071798623400680601051709485322951852228816967455981771052270364505794112147598190083697504121698585849194626862353910838838501423296809711999635545862447864269007645911396384729239521750876739109632215921567677571885264971182749861562646855826964745133472325021313960503336578653219451856343067251559031440390761296965848490765650718425243067968473158091224459039593006863652819544001517394810961919861944948255629786720068950979094733481954062320258446646060825374497302020131971479878974876956366882106829044042555933919316665924909386168595825249051293682840433054136433690950622722792084636054369147442132391258644263561669558392793376159549741801924267764648158511608557133214078737267169742276749683722550133078257041674583078534567000225281287347700091679141983577268513413944460670440712305710894074560275954457265291655310762956695994821529150753126449505447647151086015226959772778414540166260697927172396313520462007498972539609106819082652630592511020369014361394039890006382812146921319454827545503434615791294098026187247263269613784326733758445768626122462506614738162281164453171285519783094093415841037657743702666512788170916272000780694171913628639735679997374254396744688341995600354517001637516404539842803966715452007487254285465672965914252698768519514491302813155936023281003957149099483723562197015005129257249769945237314406833630744016)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20608661482529335803984065707122247,1897367391718079747066269705890943521569685096771933900583273616953731867274026580,1383022528828856266273659051483328297082521,126335341643391757310134533622992141568516176652932286779551206644109329872093683944365837,310731421695004396854714126,658902057888150384533249808,20609315139056564915545672649678609,168824288417713192375265654302869298962,34401264526974030852446775298760467,34400779250851853524535127854817044,1383022529072245182725961725909210256088853,289792312425955232286144716545143217942,19447632882839669959946362467423532065522065175,204721720061820353606535675996443287320,24502874150370311997626827445575450,2373978623799023924059309171878229022744347,13756440307162937298540858957640498896751079687071663922975,921570136452094756385246790511369381740048805796388121667484163872,755371765755535660845698836285596988591996894045426766805248253729,307090625052979846950887208,307072276311779123768197954269482524458,307097119279671312225083180,307102432014022134613876525,36672854840491326939714692990672686,760341120219373510069217230498685837326697421844455216,168831023108737699674547224665827712817,168828832142987897545842977010933571378,168829238018965774248747514017849155379,175391526543324977234647326194832509725482944962356,421300193112315582295335994739526677721780244582632879141222326070,1882536958038610293901199019560120002559152524810132345134948255200199836001804087,1383023860653188704165529812345554406776632,170161792775659068345970889264468533050,20609315177739977335663222858391356,6228813244119153518729553289971199082118493859386843701053,6228777328447256133439909844566467138893054864296153325375,6228723436303167555555886223611295981563724025814963330881,6228783315853865567328584059604254196797239379006300102482,2003751403964088922648992996705039170314070,760337465617781075234566128235168856737892828242288474,168826235717225000416272344442982408027,760343677044341231938239797716675354145413001630228318,1382991289536848310210115261612085628641119,307103758846492565115543392,2744205839009628956958930638995794232745827,1524633828094222029504603941899520264281960,51025800511809587491392287412840626323004767824996817869250413,168822178829195858077647323270211575663,3424286800458638127568761683660919983916167829613756694362945146494833,20609394343031116973591694625349490,20609394367216569377746364729270131,760297033264208338880996624379067982793051911045905549435492671361,112498119988226063457494167530258247316399464605729422389419906,126335341539602241601968011983997645276722887155213004483472960225921511126675574583566211,334986064332213166271415574582851673989,51428246151688939756080877879032971759645943461146973866303376,1436808116996563706104143819909724300123897069585309586,168831509619142915684027311861402115990,168831509619142915979247369193332285337,168826803902027533116508211254388596636,2308629782568823608051042810886903964114846,291121297052634362671634801709958406048,291121297052634362819298826292182228897,60669120781149981170811736658143068284333162174370542426103714,9220612705668694763874678787432866607241588017001957957541,2265456554239295720690380115756456711797649988492577347193337920022398369950644161972026154920,70711502715709472731020776840295568687581382255648310935166893,417994920509802315024078109723478564209979869662734318566350364594,10080223764867015636434416023464348139205027839317109226573094636660212409186719769581646694686645,28051312574282166513847772505966015448476953377585350818264898304861413303,18457648294048191446760063602335640897538194045215376345344975888855377822454009546485980925140923,418008177993878717066348171303137019962270817975103907829177753532,1034939117892725403454732066202765713864873329406460544169735326396220407790088677832825872363,168829237791150955326400902743401570284,3231292257081058091666420014291245095536011433442143842520219145159093062516711408,3424309838928045564468560326674169163947664919712260891902650656104445,676483302080053908013810976634579694414516537698295216204581625458769631252164899465161472555584495656959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8035766501772341405111908962697230642888001678694351593117907619623688762453186705790852434352979902302859926836820794968688484809632389363996840667294865109053587535701746992242058601564033678566142518662072334666947046557657554945181116648168602996114763397408796855276307494826869662168502388267789272251428580057028005775083192438213957867811582812941701130069395959019141824487559459223619577522113607067578767636844830775365963367064283732013933999043182288917699786766799376320464761522857570487613659032282275036490072153884029111918606680206363005284213604363128947943253018721684847580125068518793745585436984078949278379425896626089557860048171275675448016772511483490540715701310432710947548018478350037529728263701605992753648674467099984937766521060222901721818240014634442865518722982740385790347296899596488718719899114381942365020560739179888928035184259753851722213288423248954671858439491647066437943320672161069216672872430488436352352814470511387098069908477738008894244966987152032528717732924321253270276231660409772563633724131708940298437937172348559255951712878772380932306679629041088287671029777038027219603839803886830783259136194002164457197896470357594739945152607685850194189869504909904175403098293859653963454028572869799714129916564430860496378674287828636695183475791123503464948528046633228893898445934732754598040038279631239416810323539354653598580248457252486420018490192931583027851387189711662762133780413171544297797698551044034320772063833162721317732628266557618907069676992253419031686754879290006159383615420976214147510794679310177441911843931564441441237377717834755696799041512512618964687827592863122120256765895409720260139488014506952157704145308755331639457186818456080490408085432552924371561567447821070874529055721281279137733226396329660868238686969091370940687276315795368462441310280997616886508465398188610704938508548626624487935941225952851973319322470673811696486630048746191185861306296097817305355891330259576208760963536853498262966013480678086244144451926104732802704765836302982526918071494220945404628466690465281021436930239428585623429878577424998487328717454785860837566003866898080178783226828796381950003364904203356847520621099435932602523140193352732057192487951301359180712673947685416921758507652708012121014942724593503227889769671906563322022370725534570677663082133458968568641990587254825391965129812371620673331968340070981704660039626147646401785347108616980634881604612911633612645723059329583807137592991716111846577043075110972662399329515818386222053102852569031315901526153032297857302409517636218926650449780467288747659442812357213715074104954303984030864724008760748093354631596689989884027536252074352294258627764204489420040633531369536507261606496004127790639277368021405225432917890827445767424644589534088408724102743415298862841234827555925877012201809766482465371358702070655987155567798750395110544686905422966411530279722968496325243310316455776108339667437188709571838674178246236133186330531083264257719426642992233528126565366793757604063836995515702660137345688117396574686691455907998190198615511876527511764390562911458691401103918773731578771710903633968166578416288220344441182355892)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [417975946150668165909607580991575433790443764548015892263857289553955819364400,150207039190337294883048802781220904472775614030936569653755289265721518078244037450637366,1882543288761976915695057977178326984905403495683137632304041073696505498611851353,15421794621533476650206364338843293458073102139926515611418877350597033034196705190085,760352448551908563970845022657179883898234610020557116,126335341539602240718490536663804260008534852730207223864143930230711038155985505992417645,1034939119228332498941275276995445399696838697273069414400296473300755518520253179193987277243,1383054429246069859269482942595200363536831,15421794641435242001356643591289298467138008531631705437429361728974194634760114708957,341208008904095722158799729596999830755072620738975616336400813601313650657296996642707730754402190216994797961348464744078287359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10445761820904347560438169742555002136391966656682024417303871398327351368702341846371984049728478081175421759926700313142397834181556024809563528494957676956718986369060719094076716991677312265757045234585591041853854715785199773312370795696482025523748072122544617883631046572814578622125382504465581312049064391746630707155651097640859943815458542086120627634277527685124896419895438788210720872800193698603470969520290502438984405802626138596884955105874760414937361117873062995978770820863576516900240452470826608197407653490751362400987485461398486484311655034462992186559083200811237359350789229370906611131883053114806400227810868892316627035499694724236234774289360126643691084214091912902778011460383819035825469705095943859329437766688110994970033267915998321015238496765169535976407446271161688918814707487467126402731337511182545761734036350102272718216153743540580650969210402187125795533048394125214772662415972467487465236730489518261889940923177884058493360445793387843064617872349078721363713618715490580310821551173581311238541977133141946859275997558397106378539311998115093610756390789055437330856964860117656492851342464930238402862608478867207285933037544316695181731722669288541025808710375666342156507789399350245951677750930839485079562178426099414569405224776509940537168766013094550327386823106963789815411514683145846996751258504547918299249063788023941701456885552150915343141925888034150544156037907787086965322891230583632494914873382873342454826624114018700199035458640157475599128728499183669464698235974352940586579858066998853520552812162367814147796666221141263271796712106620734028082749833328018951813387267290764490362959902292772779655882618552105560677401372736883238981795598325844363546199677169599184476226340682218062159793537994444866266688190816938407657869047430944257851598604179953678923091567522855587882608424212336235106884747159552326244228243264781889541115727743480997971482187530733190302576828268753577623591061622066086955060151895964541325286049739162281103969058918865491463040171557295822106831938087019361057610593770440040021406220892511266646102529018944696271599015193503371469848650309059045368004070828135579438792149146262769379331215003931550024318989525542477360330998412370207054325282802419029081517935929080998026204931312722162678650225043394733862340618338855826348875245887181489264017588578441497397995630665984183292031570067349065458423439172102522429700388760437068465502579396642575695524848640928134037089239606993905031595631587743298815883456981827522484007611590808533403355150145678067526226756585173975643381402609135518416714161073354659187861924697712329716519687871291903529824713191662366153847327670112577702884326456005017684047145623325210192494708728348565861)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1882543288761410723902144084331456720956189226064193574638042901594919064821670866]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 467 s9 8704 (Replay.Compact.unpack 467 8704 1117012318580163643989967038331682943479219809049320411428358813841491787959487166222262940544039495837081703634131558188254571453869653499766952437742556282245732270397460757868952462894362932685291803980569283770638667237361790900460822699680287032690146089017374162190007306597443383057409138690776194572737157867101764930373454592451248775632444688140436095227175933135788642423974211485122464344440160621872046393738764042986939667935037960081110861500772182690214044467547159688479257200993839651906592777793567231340097657131590890344367198501906046364404787091111986648828743415608273328861472650973385869690766297870957328868405980015173106647761868469168834242186843582386542836907573077701507563857982556812577615005693369583093440965187393374132530349281938138528162339421574709829742302898229504596124824299081799125104404042798721451079284635014185521948744041165155911221701494829602821184655503449090811001253975420270025755956186979516336852567298923988083853151041963856908960565460918285440263080217699422017196267973390442784880387384394804298379998119489545643232690112027097047574776131127024615660320979112095778036555555598706631537164622932420027807463185940229179922207057405073674430960536723436394445923262839682811742592766802995790707409625417454115343369782022692155886016173153671258601557275398608634386727838406760101428233918053461182367754978586907206497155447942146124756715870984717559299697094189017591679762807754403622498474227824418602480639398926919967169881913189436565557955010233429316913126237812771834546968791760000316471507043195694405484862996071305347086773094853195418980620422356366374869763428060858782550707073796164093461958071392952269437236959291499105817662113435587693319781474498498242507456277388724577462467271631343187355036330652373644657989856661250584884624457957880949742980017874597385646770354518110463207122555294581528207607844295505536206546116997283602935833776826758281213588008819233085787607578459876108215822831675559367911932229984960467314321587101158955874460002800766399833966886609420201083459648120231105020700933123504396687073555749062888924397696675797159214381367387101780120151037392402127657725459238071096779374681779923087506724933334397896373025783320035830574303962129389237134319577937766406320145988702130271719898046143007396134214360912544798354030682725941552983201085315345874633081178359611261966097142455409705363027363005742452372938712572845762652346435801614196)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300096730576318154138711740952747054436957803483623351123976 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 9170
  rw [show get s10 9170 = 32566525313674753300096730576318154138711740952747054436957803483623351123976 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300096730576318154138711740952747054436957803483623351123976)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300096730576318154138711740952747054436957803483623351123976 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300096730576318154138711740952747054436957803483623351123976 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b49,b61,b62,b63,b65,b76,b77,b84,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b49 b61 b62 b63 b65 b76 b77 b84 b86 b91 b113 b125 b127
