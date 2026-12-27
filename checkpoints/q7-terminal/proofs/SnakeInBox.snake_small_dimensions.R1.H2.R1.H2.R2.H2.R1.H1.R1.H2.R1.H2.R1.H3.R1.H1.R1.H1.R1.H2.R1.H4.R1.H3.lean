import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4342029) (.fork (leaf 4374797) (leaf 43433863536647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 683387635040142859982180859908)) (.fork (leaf 4243733) (leaf 4276501))) (.fork (.fork (leaf 4325653) (leaf 4374805)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (leaf 17044242358287))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 4374821)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 732891937394506634678946267144)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238554634722770956)) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004))) (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416605737) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (leaf 4243763))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (.fork (leaf 64324987412501) (leaf 64324987297813)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4325687)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 33539064487963)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 106107234672701))) (.fork (.fork (leaf 106107234672697) (leaf 106107234672689)) (.fork (leaf 106107234672673) (leaf 106111529656383)))) (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656305)) (.fork (leaf 106107234656289) (leaf 106111529656381))) (.fork (.fork (leaf 106107234623537) (leaf 106107234623521)) (.fork (leaf 106111529656377) (.fork (leaf 106107234557985) (leaf 106111529656369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 802244386511814693860875452420)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259986953)) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 52232238784527))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (leaf 831958574674898568059919368208))) (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4309329) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4391255) (leaf 66526426882121))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 861672762837928402911524126748))) (.fork (.fork (leaf 4227421) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 866625127531766708720460546078)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38, 62, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930565173291)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 68726792478765) (.fork (leaf 901291679798411096616602468428) (leaf 4243821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438643) (leaf 66528440393843)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70926621139061) (leaf 66528440393833)))) (.fork (.fork (.fork (leaf 70926621139049) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4391293)))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 4260223))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 112709673787525))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 114912723607693) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 99516071190661))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 4424085) (.fork (leaf 118207768879239) (leaf 119311441272983)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473241) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4440477) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517145063557) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 1039938548413040041170150916132) (leaf 1039938548413022026771641434148)) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4506021)) (.fork (leaf 4555173) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 128105521160329) (leaf 128104447156265)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 130303739076749) (leaf 1059748006745675908585750626348)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)) (.fork (leaf 4506031) (leaf 106114751783081)))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 138001394393243) (leaf 106115557187765)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1099366924185760434108920725564) (leaf 4522429)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691192385) (leaf 106115557171265))) (.fork (.fork (leaf 106114751668289) (leaf 141300197630017)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 4440517) (leaf 4587973))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 119311441666247) (leaf 4456903))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 128107668906121) (leaf 128106594639945))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 131405532717199) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 4407759) (leaf 123709085573325)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 135804653068487)) (.fork (leaf 1163737994057486516208356474966) (leaf 123710025179351))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))) (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 123709890977997) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 130307497681061)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 4473321) (leaf 4555241)) (.fork (leaf 131407546245347) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 132507192090831))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (.fork (leaf 4489711) (leaf 4555247)) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204444672231) (leaf 140204310421719)) (.fork (leaf 140204310323415) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 4522487) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 140204713140443)) (.fork (leaf 140204713140411) (leaf 140204713140347))) (.fork (.fork (leaf 139105067229307) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 140204578824415)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310388959) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 141304359002305) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1433647))) (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1499191) (.fork (leaf 1548349) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 11 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 22 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 26 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1761367) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 95119097569321) (leaf 110512260587561))) (.fork (.fork (leaf 138000051691561) (leaf 138002199175241)) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 1138755) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 14362001419) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 19 21 (by decide)),(uniqueC h sub rfl (by decide) 19 35 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 35 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 116557896908816)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 17046683667) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 0 62 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 1335363)) (.fork (leaf 13825064995) (leaf 14227767331))) (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 95668786282536))) (.fork (.fork (leaf 11274838056) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 138549740404776) (leaf 139649252048936)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩,⟨(jointC h 16 1 62 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 61 0 (by decide)),(jointC h 19 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422)))))) :=
  ⟨⟨⟨⟨(jointC h 21 0 41 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 17046683715))) (.fork (.fork (leaf 17047249022) (leaf 116561655005256)) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 117661971955796) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 138555109113976)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 3088395) (leaf 3137547)))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3514507))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4186251))) (.fork (.fork (leaf 28522446864) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2465811) (leaf 2482195)) (.fork (leaf 2547731) (leaf 3088403))) (.fork (.fork (leaf 3137555) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3940371) (leaf 4071443)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 21 0 (by decide)),(endpointC h 8 0 22 0 (by decide))⟩,⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 62 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 22482714648)) (.fork (leaf 25301286936) (leaf 26911899672))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3137571) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 62 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3776675)) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4186275))) (.fork (.fork (leaf 25301418024) (leaf 26912030760)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301450796) (leaf 18859016238)) (.fork (leaf 20201193518) (leaf 22482894894))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 18859065396)) (.fork (leaf 23019814964) (leaf 26912129076))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2465859)))))) :=
  ⟨⟨⟨⟨(endpointC h 21 0 59 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 21 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465987) (leaf 2482243)) (.fork (leaf 2482371) (leaf 2629699))) (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3137603)))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (leaf 3514563))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4186307) (leaf 32281002056))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (.fork (leaf 25301729358) (leaf 32281051214)) (.fork (leaf 33354793038) (leaf 18859327572))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20335722580) (.fork (leaf 20872593492) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 21 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 26 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 25301778516)) (.fork (leaf 25570213972) (leaf 25704431700))) (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (leaf 28791439444)))) (.fork (.fork (.fork (leaf 30670487636) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (.fork (leaf 34160148564) (leaf 34294366292)) (.fork (leaf 18859343958) (.fork (leaf 19933085782) (leaf 20201521238)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 41 0 62 1 (by decide))⟩,⟨(endpointC h 42 0 11 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 25301794902) (leaf 25570230358))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 34294382678)) (.fork (leaf 26912686200) (leaf 30670782584))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 42 0 62 1 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22483533948) (leaf 23020404860)) (.fork (leaf 25302106236) (leaf 25704759420)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 31610339452) (leaf 32281428092)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355169916) (leaf 33892040828)) (.fork (leaf 34294694012) (leaf 18859671678))) (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 21544026238)))) (.fork (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 25302122622) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28523348094)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(endpointC h 61 0 62 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 19 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4342029) (.fork (leaf 4374797) (leaf 43433863536647)))))) (.fork (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 683387635040142859982180859908)) (.fork (leaf 4243733) (leaf 4276501))) (.fork (.fork (leaf 4325653) (leaf 4374805)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 18143619768341)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 15944730714125) (leaf 17044242358287))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 723006552590849304252500951044) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 4374821)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 732891937394506634678946267144)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 742816011366238556284191539212) (leaf 742816011366238554634722770956)) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366184511439194325004))) (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416605737) (leaf 757673105447744465411428859922)) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (.fork (leaf 64324987412501) (leaf 64324987297813)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4325687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 33539064487963)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 69823350956091)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 106107234672701))) (.fork (.fork (leaf 106107234672697) (leaf 106107234672689)) (.fork (leaf 106107234672673) (leaf 106111529656383)))) (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656305)) (.fork (leaf 106107234656289) (leaf 106111529656381))) (.fork (.fork (leaf 106107234623537) (leaf 106107234623521)) (.fork (leaf 106111529656377) (.fork (leaf 106107234557985) (leaf 106111529656369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 802244386511814693860875452420)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4342085)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4260167) (leaf 57729259986953)) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 66527500640329))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 52232238784527))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (leaf 831958574674898568059919368208))) (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4309329) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4391255) (leaf 66526426882121))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 861672762837928402911524126748))) (.fork (.fork (leaf 4227421) (leaf 69825364451407)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 866625127531766708720460546078)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4366867) (leaf 124801482793059))) (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930565173291)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 58830516477995)) (.fork (leaf 68726792478765) (.fork (leaf 901291679798411096616602468428) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438643) (leaf 66528440393843)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 70926621139061) (leaf 66528440393833)))) (.fork (.fork (.fork (leaf 70926621139049) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))))) (.fork (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4391293)))) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (leaf 4260223))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 970605443289509498214958530568) (leaf 4424073))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 112709673787525))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 114912723607693) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 99516071190661))) (.fork (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724)) (.fork (leaf 4424085) (.fork (leaf 118207768879239) (leaf 119311441272983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473241) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4440477) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517145063557) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 1039938548413040041170150916132) (leaf 1039938548413022026771641434148)) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4506021)) (.fork (leaf 4555173) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 1044890913106887354177939357734)) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 128105521160329) (leaf 128104447156265)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 130303739076749) (leaf 1059748006745675908585750626348)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686)) (.fork (leaf 4506031) (leaf 106114751783081)))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 134702859460757) (leaf 1079557465668652625654730358836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 138001394393243) (leaf 106115557187765)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 1099366924185760434108920725564) (leaf 4522429)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 106115691421761)) (.fork (leaf 106115691192385) (leaf 106115557171265))) (.fork (.fork (leaf 106114751668289) (leaf 141300197630017)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 4440517) (leaf 4587973))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 119311441666247) (leaf 4456903))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 128107668906121) (leaf 128106594639945))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 1129071441495734758279361364104)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 131405532717199) (leaf 122609439662223))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 4407759) (leaf 123709085573325)))))) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 1153833264669796396540917596242)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 135804653068487)) (.fork (leaf 1163737994057486516208356474966) (leaf 123710025179351))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))) (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 123709890977997) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 130307497681061)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803273))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 4473321) (leaf 4555241)) (.fork (leaf 131407546245347) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 132507057873101)) (.fork (leaf 132507057873069) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 132507192090831))))) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (.fork (leaf 4489711) (leaf 4555247)) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204444672231) (leaf 140204310421719)) (.fork (leaf 140204310323415) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (leaf 4522487) (leaf 136905775456473)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 140204713140443)) (.fork (leaf 140204713140411) (leaf 140204713140347))) (.fork (.fork (leaf 139105067229307) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083)))) (.fork (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204310388959) (leaf 140204310257855)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 141304359002305) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1253401)) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1433647))) (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1499191) (.fork (leaf 1548349) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1761367) (leaf 1777753)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 95119097569321) (leaf 110512260587561))) (.fork (.fork (leaf 138000051691561) (leaf 138002199175241)) (.fork (leaf 9664815120) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 1138755) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 14362001419) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 116557896908816)) (.fork (leaf 138548129792016) (leaf 10200743955))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 17046683667) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 1335363)) (.fork (leaf 13825064995) (leaf 14227767331))) (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (.fork (leaf 16912769148) (leaf 17046683683)) (.fork (leaf 17046986878) (leaf 95668786282536))) (.fork (.fork (leaf 11274838056) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 138549740404776) (leaf 139649252048936)))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 17046683715))) (.fork (.fork (leaf 17047249022) (leaf 116561655005256)) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 117661971955796) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 138555109113976)))))) (.fork (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 3088395) (leaf 3137547)))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (leaf 3514507))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4137099) (leaf 4186251))) (.fork (.fork (leaf 28522446864) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 2301971)))) (.fork (.fork (.fork (leaf 2465811) (leaf 2482195)) (.fork (leaf 2547731) (leaf 3088403))) (.fork (.fork (leaf 3137555) (leaf 3285011)) (.fork (leaf 3285139) (.fork (leaf 3940371) (leaf 4071443)))))) (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 22482714648)) (.fork (leaf 25301286936) (leaf 26911899672))) (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3137571) (.fork (leaf 3285027) (leaf 3285155))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481763) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3678371))) (.fork (.fork (leaf 3743907) (leaf 3776675)) (.fork (leaf 3940387) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4186275))) (.fork (.fork (leaf 25301418024) (leaf 26912030760)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800)))))) (.fork (.fork (.fork (.fork (leaf 25301450796) (leaf 18859016238)) (.fork (leaf 20201193518) (leaf 22482894894))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 32280789038) (leaf 18859065396)) (.fork (leaf 23019814964) (leaf 26912129076))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2465859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2465987) (leaf 2482243)) (.fork (leaf 2482371) (leaf 2629699))) (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3137603)))) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3481795) (leaf 3514563))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071491)))))) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4186307) (leaf 32281002056))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (.fork (leaf 25301729358) (leaf 32281051214)) (.fork (leaf 33354793038) (leaf 18859327572))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20335722580) (.fork (leaf 20872593492) (leaf 21543682132)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 25301778516)) (.fork (leaf 25570213972) (leaf 25704431700))) (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (leaf 28791439444)))) (.fork (.fork (.fork (leaf 30670487636) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (.fork (leaf 34160148564) (leaf 34294366292)) (.fork (leaf 18859343958) (.fork (leaf 19933085782) (leaf 20201521238)))))) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 25301794902) (leaf 25570230358))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (.fork (leaf 34160164950) (leaf 34294382678)) (.fork (leaf 26912686200) (leaf 30670782584))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 18859655292) (.fork (leaf 19933397116) (leaf 20201832572))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22483533948) (leaf 23020404860)) (.fork (leaf 25302106236) (leaf 25704759420)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 31610339452) (leaf 32281428092)))))) (.fork (.fork (.fork (.fork (leaf 33355169916) (leaf 33892040828)) (.fork (leaf 34294694012) (leaf 18859671678))) (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 21544026238)))) (.fork (.fork (.fork (leaf 22080897150) (leaf 22483550334)) (.fork (leaf 25302122622) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28523348094)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169728,2795589178279578608743152335584827031729545696354209435652,40648345780556591932503439260585991,42512821916204311943080085215842312,147385978889,32453915510862602248068972507795470,10397347780615468719630871670534841109873695134828451991573,43242988661935772078342186262138904,1633491618855266675556297331061085337686041,32886730854116157514563312765433374896712696565788,41657524977320113908159717963498964063937754140704,43162096766047774152942870219264036,145238757413,329669314667782341296265542130132848678,36997412993723310739679069849522216,138792112173,139865002030,265863855316467392913848121517423464500,45110475893359959425771834543509570,140940972099,139867361352,265862476152207873676006382408867254345,144158920779,146314006605,43812540278438790198256112732475470,43567507215594198805125342282715216,3030615042274273091762011050065,3387150241382492752300443734098,143085310035,101209378900,138791325783,2482854357434467581172826530653520412282968,265862476152228425857607645678338052187,148458934367,145240330338,4318229862674610502618921439334,42837716812101885105776616469958762,265862476152228425414939831104837259390,42918232394773811676058716882440323,2911758289621937579575088451716,22717160450618391629140803428028552,265862475864986437616253342092771201162,138793685135,652585335249784703361680918817368696437823461369974936,6253333172773007740469270964574681917155052804958243655833,6253333166194733567877153913626672431593925276765828812954,419654085438312279326099601340791146621617705600959562864902410396,3050424501049698372594479272093,40242836246227191659959081829175455,4001278522268382470111870193824,30506655569610208934367595385622694,133428187304,147386044585,146312433834,11182284813075556605964545660575170697285347266140484145330,1633483645677554510311172474085611565093049,281815159094116242641683191685897785535,34888270203713845317000629931151553,196739374185465904240951760203689398470,196739374185455023465907422772567740615,196739374185465904240987789000708427977,146311647437,196739374185455022727911539234283032783,148457951440,329669314529127012709926804134576001233,359573374264642447558306750726520049876,148459786455,319035490681676628510171989515533553880,367548742239351942795729593088202117338,147387617500,149533528285,3228670945582637651057015197918,3070233959825051595825392324831,24502240267035117713557344344019169,148461097186,265862476112593792714022118791179669731,149534314724,196739374185455023761055319146969141477,2177945404152109054947954768107927327215846,45516262685145530513867681840500969,329669233399483760924209078747272843498,32453905637567794908869738300444908,147384471789,150605435118,2674006099871630507778622296303,265862476152207871757418897952702206194,11285489357459730314209831646181023540432605432,4991675297234983329838289686778,30506011840787713978853240725082363,42837340469862738669863241236418817,43486615319706200879726026239840518,364226159206012523582201179997349744908,366884615197582355328008794117910434062,44786056320496519528026326890844431,45434994447018386152554990564086034,138791063827,138790015252,138791194901,138792374550,138792636695,41944676733798531495709248820711704,41944914447302065171209562179834137,41945152189828673927506035142103322,139863691547,139863953692,139864477981,139864740126,139864936735,139865526560,139866837281,42269195287456958222492404841287970,42269433000960491897992718200410403,42269670743487100654289191162679588,145239281957,145239806246,359573861220765318027037855286368538919,43893531317140859200334999466348840,146311123241,146313744682,146312171820,362231830256212279304114364847080739117,362232317212335149772845469406929228078,44218049870799285927118155486925103,140938350896,140937826609,140938744114,140937695539,140939268404,140939399477,42593713841115384949275560861864246,42594189297145527381072347183255863,142012092728,142012289337,142013141306,142013206843,142013403452,143084917053,143086752062,143086883135,43242750948432238402841872903016768,144158658881,144159052098,144159445315,144159576388,43567269502090665129625028923593029,147386569030,147384996167,147387093320,364890286247782111049921978967641428297,44542568424457712653901311507501386,148457886027,148458606924,148458737997,148459917646,44867086978116139380684467528077647,149531627856,149531693393,370207198230921774541537207208762806610,370207685187044645010268311768611295571,372865654222491606287344821329323495764,42188679704785031652210304428806485,42513198258443458378993460449382742,10385237520852339916978208663146839,10385257331520041161886863639712088,142237780994484404413247044098303463769,140908552978892447911777152639637131610,136920868932116578407367478263638135131,168822341306323534442644873271630106972,167493113290731577941174981812963774813,44217831937731452542039522345357662,44137058832097216925039268753051999,44786095939414070378605580794204512,45110614493072497105388736814780769,20771099043283620086169228716380514,20771099043283620086169229522375011,20771118853951321331077884498940260,170156843362579415745898352436516950373,170161630040958856925046689788579418470,59180650076475635110247,5060955201504153887276389765480,2297891165050670612877856215401,2248321579669011972827378880874,22718210241905592385379408646771051,309729758638744421663963269552958673260,22392612161006119100650665973748077,30506655569610208934435771281084782,3723877189607836879129082040687,16876707997218406375844691342528880,14280401111625964032904256090018161,30506655569610208934367595385098610,34076795542902018729905407094002035,3446574990340905871745498354036,3327718239459457803828832244085,4991683760158820860556136419702,4991683760158820886948710453623,4991683760158784831759117455736,4991683760158820886944415486329,4734189810298395324043813130620,4654951976229946064833425903997,3763492480381300689683561189758,4318229862674610502622679535999,4318229862674610502622680060288,4318229862084260642467617575297,4040897443361007893924746105218,4040858754192879256252285456771,3466384448821147227396076671364,3783299521305050712456902414725,5051104882929962842485103202694,4575714142308998702819847901575,280485769175771770241790212776003834248,2990996125904086208419263091081,2990996125904086208418188562826,279156378920697935011847119112842121611,279156378920707606418404036146239771020,279156378920707607008699846504945422733,4892646137688395506226247963022,22717160450618391376939224295739791,3070233959825051595828613550480,2773092081736095763897082188177,264533085590115235525574396691014422930,2773092081736095763896545317267,3050424501049698372590720651668,2891948832027175977058364952981,2614616409171798506208734876054,3070233959825051595828614074775,3605031317730906067128516219288,3307908780684086572791647113625,3307908778618033211142551572890,3307908780684068547398021353883,3307908780684086572792720855452,3208861486807248399025861431709,300424026853304950734035560866265567646,3882421773158037992859834126751,4952060006904763897976056320416,2654235326722504952678078091682,4833217761362263787724288037283,219339008541363719832000028015075627428,3723878398533908730527935631781,3723878398533908756916214698406,3723878398533908756920509665703,22717160450618391629160596516934056,4674761433972263605541853204905,301753417108369114557421737496029630891,3723878398533872701730916667820,5031297842006212819711761977773,4952064842608042356492755145134,2990996125904086208419262304688,34401264537855839076643503055573425,40891873363221060489675871935041970,25151445760794124894372229282468275,319035409274727554664651217958094246324,40242687682544654353612947718672821,319035409274728764623614601508596748726,24016036887874255870778056203440567,33103031893494947303777252793356728,200729086443508504259230918422594785721,3723878398533854687332407185850,30506001937267399695828636403503547,24016036887874255690620872673104316,329669071140214182609396199533116395965,265863855356081473728528659517924708798,186104251986515618374639465939916263871,32453885830527166342785339377586624,1633483645677465335101701434026762185347521,32291636424574613711617968346075586,1221353543926292782081726249414979082965652575416226244,30506011840787713996916018015605190,271180605188872149213038052640083808711,2983740696215723957726128609888163857043913,30506011845625926573037897893188042,2482843722555667435134981601133584575631819,133427532236,33103031893493618976058963810030030,34888270207340622775844516380742096,16876708003264511321536722106847699,41216391921714895419078755432960468,724429103592760930812345532646027536021644180965691861,329669071140206929202052464347744571863,329669233399483758415451884722773823960,13630809339458528983141885960884699,30506011845625926320801134388351452,196739374185465904241131917391782220254,55639722121949175288290,41472622673340239647204,5051103672675887547364136161765,281815159430835933474880638422035304935,25151356602513600131865297724051945,199398154735197429860928588432487322091,40891873363221060489675871934517740,40972567180234978886234818258538992,40323530072918125432668506217386482,11330123519617449889640459698842352309521945078,36835133924360283479665662222242295,471342678669130975854173126450820858784991299512947127220377484185426857136634,190377403960798534542073443422824616707608105030143]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 101789335507849957844003113775865946409648844496510576881512316105773329808409667631417526132272255607765597031584593540542726884719084283128047870994404574369261012988305668899489605960197547241238879052662598769038072549065774937960844519503599470568045859688851411357174966748111430729891756720018388558608227886006134682720816438251629068295890355038327192359268065134550719964994230647820211840270850704881014227756348696383908473525463454376900601099849413255797051227207702117580407440031505295336962924827993232135031525662754659817181037860491016487011290191557792770769479632738857848985882250844127583658712221399556870017282997318175247716745973894046494958751561163773346100876258668597360715668839769990899013634864627403948788916367729793537163432549733693061992932823124906844554886651895611027073173720971360900504961246534258157783826984527538439413041219200380915720443878416170757640094087522295719047337624901609533086781718947553634677518580025530013393930143493875380227847269787999259645174601520155542177209118477276112815409605360267931936285006280261043521075744169533229809977564226140527146557171212273513519561704691110951344246751509447950382241460762251340778442325699340075987208190284109335161837494341885883313281146174472858760997132496590530464394359753853058816768053993993339232425852887705355834296619174032811824855422774743718882113958083047124933114447172568972383380947947250994740314810875688274319967465829733313139112228547538510451805024495549087449389319133147261886617500605555631428421437089717705952678745113527564105987225425170816130706264235658529838548952419911019197299211624551799417498469806829730831341959993511254311025490887864464107599770561296806835560508015158330055211786008440381566049797956004147713956579207042517944777725652194812670346964747741787304039179532460126502370210699780814161518648693216648380536443634197068618761711224245866982123711156566700832395167454616174670680195416468190791710124478933787238133924851864829873884294061872813970195390973350684902192071341057112766469105372379436525993220604405554763512433925091952466450837458296808592043369043157895052206596762746451569556646163495579157781685288352954406935574385920150868192369128242127630138760058447487263194822566004267108728752206590982683499611758721344066382663485588884723478286250652251006227302958869985845515513657399157451122412932654755514611208646324417742752995596975808005249434517813077595944112217432523243712413530639014892286918434505983112206572019436869205475039254703072829410684367005655279373438777539077052572498408643743435374047665398561575250125858954248507732884265151491764074160292186496160760956483711311950105398457660069005369762142747229408445581642229754441382520594471173085841064884917889371166048680222463297160194139322192882342683400732326816532832135887469765431606849402497095417597288327903347577332428844307585739175000109483566269223374797518433849674067272277839764261439299526089748307721692261224457198956034135653023005068390538012411872431235964002457226016513298468937805668417513418220503713761072365994626045631492230730624073871646738732406585065654998567309707452875773004392073558081525621988614020561151040920881708701916689196262903495075146665395453580969653462131763631693330302753390502335924455265041021620654293766819016692171297935383298951621545282412339873483756936302825643891403695332706268470871356090156120840397929907956716788855974995096608064811583238966324777800872809846731869175101597018234283253929105598700810394838208433148355519154399200177478485144732037105923903820252744520537117371475758745189459952477783197157384662252216517562352382827539598062709671568133552680065521543096455689396775624077792380540704343522934609803503572633372808551046324787888682050564765196124429253041606610854642351580472521112375744618209422390202002249737374910546996821498530961433640408140313727900695587250586559584713420839510341156726274027013357299821255571925016723821285192680119543537103469446717407384650247552350314203413496086241755633750257891681730289635465413841120616151507271849492302108723334104083279321839221746347285959986245036818470611167490477931937569282764596987926314086023829726591146249436694870982021238496532748334450459331599027769983429091826050276388584753098706291613333519029247865694464820693384689880634)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15659525655501925509137795014300165,35569628373830396744208,3451282952043067304059568562065007983316980492264616952046611205853717,359590979574441782865329496526110200345,24016036887874255870778056202523162,3138748439698822351143627207897035612669799578315847209502,22717170371062339221214503979192864,37484250253795317373366051679605282,108675438576186990391265663077750322903467409250595213524210214,32291804823107943934244923040174631,7224068506856297000,30694478365452695750578505420792423932226797933101,77468508132965402132797759050947370323053348786735,3724022261739514582722989003312,2504637082432525656116913580300826929664562,175755920610967310222256269048404811150533945987639,40891873363220617767842298336121401,16714210981492461002205270024589886,24016036887874255834744861137048127,41216391921714747845126165756547650,142242000547817781380734565951855661636,2177964679743216948405753035524182314062406,1611696933888469919870675388316972138893895,1611718202510116595827754823650566471946824,19148843016445345784024781799428683,34238985495089327422093531833012820,40891873363220765539929082092589653,30506011848043778176238359223702103,1520705618576899636024408867811401691915327575013593692,304680595463693408355881566,30587577290922746492262432213406315,5877959566509269161968033937298387042741341392893330652418700718248557,39025891684520515013292452289843824,346269247864191388985578384743951602290,34076706411219190308679180481565299,10397706959259821905587907771238521048732123307904255398516,24502240267034084713908012895900278,40242836246230734011422724123431543,23772113184956777227649297989833340,42593892126243182842902128254620285,19311102275136391848334428920025726,2945653662325466870554523073112915462197890,581524607326805350941332111,369546153927249896139770590396387693200,319035247015451934377179498607323124371,199400832379793295355993326545542648468,329669314529122173022097551713954697879,40891873363220765053507331081671323,3005543359471568470718633592270626763707040,2945653665165390475322734603353794166788771,2983740696215723957724948018267446445740711,4040896234435188279295571399338,41378641286560870842098582277296811,5934523216631897545214734603505611233132382755049710424749,34076706411218009645000873595736750,319035247015451933934385583244255957679,348278099692785807195385091746758464178,380176407275923842260080016913644009504578146004177590,30992789678531418158289324976575161,319035490404372015081094682800634729149,3211666669366701461346791100682493295813825217,4549820300882783025811615125787954563738866377,4179574539400897930092743856844,329669071140206931710809658372243591885,199398154903615306151893098024061506254,35374939030194263183035345489990352,5877959566509269161968033937276606977173018738614045276745110116766419,353595011656118440685056017081438376661,319035409552038212575270650831606649560,11240909647793338245559957897831933917141209818,329669314529129430118718006656287380187,319035490404374433523083748017005662942,38944752108731390824156412240728799,6154882267792998118155890910144099388672193548376363832038,329668097535028354859142040314178966248,21824526406976074435153575544984297,281815159004974887520666802760361186029,24502240317810002155390567042978542,3005543358903552040124077004020906667414257,6154876281482291610777537947851024582776945037676667802355,5934544171277087389348845093553998221389823392284544733941,981873346420790777589646252755808890103416147543200504,36672854840491326993900825301062393,5934523216631897545214735171660668143236230680552571278077,2991065041759606170366186558207,319035409512424132498784145951800955648,265865153628345960063431576791345009415,32453915510862602247805089448629001,16876708003264511321536723452793612,610538826997556451134280465,40242836246230733434821234062299923,2983765287988628409056977617394993598173973,38944762012252738395109109116441367,5422347146567455512,1197407569992621785689112292567490223501408153194992415,25151356598886822673008211764941600,28396621437383982880448229996860193,2943948836627406061170542579514286872836805412,265862475864997320162473371773761491749,329669233518336882371614941388966728488,688508681012140359017604575931938750059026094043566891,30506011840789484866284316842038062,30506011848043778176200975827374896,3050435390384248141810139534131,6253303244507140084023361384240612308236808372225772753716,6253327192673950806144126313478777309407948050912827282230,42920094367816433475779484060848952,41378651200962255659681165497799483,4199315081582879372452476130108,343611360027678467343618696126251766590,319035490642062547843209503895595258694,181247613132942775188839916603676337493441341592392,41216362200273177273371357299479369,38944762012252443229196128323900237,38944752108731390950257203954586446,30830530399283615249887734573470548,319035490404374432932787937660447494997,329669071140206928759114396404884706137,40242806535669791108290323269817182,16771848274915366012720954539729816705060508513,30992789678531418158304713575732066,30506011840789780320482652052034404,40242826342710419710403518674768741,2901987845635574478656581802473863678071654,2177945402286038239729172541724987471958888,617792381915244226182517609,5458375943586419562,6791441433288086379,513824761428386117157786476,37808897559263049245678477169529712,2060145019191591904061881324401,1743213026321420719620910224242,4159765080920656583240406111091,2060145019929749903983484867444,1663917155695621200561049801589,359067793765890657222759286,4159752987235241874657971901303,23853123972656866553195402505589624,21905457970150020451226353882207097,23690844888787910067430565584409466,26286993318060046896767398479762300,21743495796512383939867094728938365,219339008541363719832000028019639030654,4258822046794509613990517609343,18824324433768419273541642602255232,3070244848864453459868679607169,3050435390384248141813898154883,32454242386275208689749951699653508,38944613459448024149449728915936133,5031294214638314015085836276614,32454083905771664273469045863879559,22717170344465823363538493326463880,5467047890685610293948526236553,5397684562711358952885683884938,2052697564505547653836002778307406487196555,2052697564505547653836002778340392372900748,33103031893494947519934639596868493,20446451717255293473953898838627214,2052697564506023028860735139029302324073360,30506011840789780032221489575269266,40242826342711010006213877380420500,319035409274733599146247396112355824533,93545561356060204714899865099659102965059048575895,936568737681099577862738404155463601230746,149091008780065037605456717042326952270141921432476,13756314599388962306612601905045984443723662412107622126493,600867420440639417736631199,557346090934512767447208864,552510387656054250748384161,24826798475877689233681513030194082,2654235326575021078678824129443,38944692687610538143571344817656740,3723874771756449886634237399973,38944732301691795347797735627559846,40242806535670676552005861328294823,65803601433731127897626039295072637864,85080409446554082099369484404278956969,206040644029019903623022908975491158954,12359528821989312799237985920685984221209316862271096361899,265862395022569457150593067184948777900,682522370216331981266367308816664260742696579677950894,24826887625700455607336920120660912,24826798475878131955539282059432881,35374939041075628631368500943393714,281815159173355286816489700222483829683,9220421163822180017854325777271344176956984124184643867577,38944613459446990969652016743191484,25151445760794124876340239392347070,41378651200961517447611655521014719,265865153390682024259572017104729674688,329669314529125799651982443004286211010,32453885800301659398955601280635843,265862476152228424824644020745326302149,2613538738366220733375176948666413886739398,398260517692238737646134997170160020806048051089783253781185172423,36835223056044292726752563427382216,2177964679743216948405753035524183924675529,303081509101033622452874475175386780619,38944732301690909904082197569082317,353584951580955029456525739244800512976,329669314667782341887047811617607128017,3675935693090227584982717729958643068841911284626034288713728709578944121322214354,448722618610186872551199805298626924694415645033979433433156807033506044187603,40242836246231619887547615263855573,319035409274728763442752692241749251030,296749918037592283256314193903377695285726636734640142763117549457535563568090,4549820300882783025817662116213393128603882459,65889364111673704970863354315557149907776909244818721911968734,1269244030291959327686967436775906578484686077534147553,356903639985527626072656766729055212515,25151356629111296328960446655402980,3723877189607836876930057802725,1484780446785067220994414897568717773987419507168154600,319035490681676628362598036925857141737,319035247173919140771102373584718271467,3114405128404368115794575498863585692045426717101557879789,30506011845625926320801136804271086,59460827296920820355150501429657162094005705915736329411466224,43812263020971992112173861098853361,249905249039367585910831365520098104306,20446788388587765793299765674251252,168832402253072904805204450328117482487,24307807068381469058846105047862208944503783713333265234498553,364893693870897575223543788468831917052,6253321201613096363045463260836303457914091384723305272317,2079946741502757970475584011403729787982847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 199901195869844331490397656954978662151373466387845320069370131959558091029013827847423478608328435599250251851185762047575697466497086372692570643181231829314085051595373762585175685120430079096034318595447981253439245542692070944332762283864397334021855658451946952873412852622063837939486901217680997904117065447277142828946156810180817581017072318541239888193179171208473933536831686997680311424413227898022440468337655333216810912218347036529641646609654774462499388161434496869422486782807627095079971983175004448914177756467170392937699366187804088448643578676357572304182300395069109989459253924068852852110384504010220612037349089811280423481190299151714852872107580573473385302207419825693477736031910837755899116936098253372565157011209136216804024847254457863749890296020014837869519708683143543793247654524112751547677190930861860381363753595709644993233646414626927124318457065238545802720249400893050023979731026288841564957883928345721287717392684109013134599860989272277013204664715967143830833187412431335398750784456487645464678183144757880105240055021083795265107093412516087228543506887598144618849769653563504707889263955448448386052106321896937434290534288257187734824667115747988160777974555308118074061190304191143515185577510681626168105283729306221579749281841071763644898208814174961990696212134292707106446658398956405099756555705532872986730430130800594265494595282690170503175145682124788335596333824408110934734911122406431489079078470888888831256930675227548971413579434766962454887245576034094989820484022820326883103661863519594206997483370821638235177754900190791399101342716982865100503839705017732293856660911533114989165263555706963340353417731773759864480823215060394216705087541855119929982034045884323445120671214625601467428868058759174737911951111953701807383734660588775928572505014808660534781718183960921662398711565156045054561783041354380330323268539181521001596930027486051804154713882719402392541757441539928861760425849209703580451131091375584150776364742730583367384559355575474135871258614167866632511469550107347293694500320174463068198341018552002554993306018991182342945732670233287698315866194734874081190872082230517774514880825261687865163294060120584173187009934077896724877965029375055515514956058787334006013127190402844344024459233643650425594620615518572933495927118192788259906337505398676097023234087959217668489245358196309969174911917472842939166682518636334300063101294615761926634952689756823679052066921839012452060528899717855059129296303802911936878525036724616572220928384363215853122363492836772788638514174505255638445140886334146107675638287120075849711099816600473909344063917511484529339456962598293301573927843562251255743706995896666662955887534284721847070560169801033367444475545634742615119624608577510738313490522226885435929123487049336905738291170238986670121222153590233026989078985691915353475895402726689211365411328181707579760614944532417154701044571384391114665440368972319329450239296121925355869531222751963807094014442507992348549164048506914075748775411981378387764234268162682134043810297588408030236074616511798194145298598664069072515680152324127103310221104813348550658975951616959281923022661409697748830442578397991884146346170074299709147955602059246953458780054276322284717538915881237923238037259340920015927971534428063654192268854603315801415618419784429414307114862505034084981845016926544384606758416286548734948549993674085380359421946352204320258835381304597734437095286046534932085835295213512447524322412814564973120326840779376647059043582468627785869723549498007666873789472564361072260692490440649279953162788193635466052168017184972383438341923720291079317351842490235835397729108398274930561623604068596068227795486618446241663984347183033447349496515698342073103853501620286440478272860465395623900929721321847716188979442814281249760137133740953699788946767805254189373918769324834431865424964076450675303933719651514923832725341704867349967324471468692446315194208209328809314348558580272667283752379315098433914082499170410441)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2079974655777764252457347415102635594781696,3030625928657181679599436796929,329669314667782341296265579513528194050,140912772552032865212682853712222491651,329669314529127012709926773347981988869,256314707179032971120514054,4044413297653968039321562284587266197093192331859599661003142349296668,16226908237829729717828490520269855,30992789678531418158304714381038624,16226957768730665740421124818310185,8043506453878359890021816369293685173908588879390431089706,13782289708773955664460085886636428032787337398261120539094718984762043396232711345203,8926152039459014417728471069418556535054937307836848673847,2696187211640892872305604800912832100675209005459078126136595797087306,339710811823014592576066635,170161792894512194073850083318678819917,1383067729964322290150238304213987380171855,3451291179967539321426803642734469207572303854092411416840104468419671,6253303241950092136101340966447830304261672444365271340125,1633496273343425314771641888975639405499486,92450728783639679303792451888141683600942470403169,22123727749190213382068843521576820494615123046,11240887863074984912197657628619219585390285929,1312269721648179383401867468819240550077549,27720662384086553452286364789491611464355521053596027486810133522032923773,1312283014496193291754146324049883355026559,2967267591337741304600777894913235848331333398338193167489,3942829227850901640995960041522040355719261147411567730309374986799616428714595459,218039642162074559149491884167266422616422612652953838124147084461761010603142,2613555352742562845692783297233950450586760,396611798694783839556142112187066295697805249262219105654372308106,21410087558648823516468233765122735328199120012,12162782652464525098314664879421233575743419268890211259534,41468604950067456087183,4922305909873121660577430901906,4763849584844592985390343001240,1436887037817457748089497014821253850370454123369731226,1725635716051836405838693276455830896361808390206009058356040403358876,5709589710994560870799236688023364626264036510,181237443916895035462965263866134124828507939214496,2613538739745424584005638087542856827475114,4044388613277631281938988920512684348084768828355571490517865617003691,329675723770556926507013382927948453084,5003405920027602490258951112504505531403355423756286064237692667478392436144348120191312611805168492463493977720924247267,11717663025620073232092504571754815812866417212071006568453094938171386951728793490678,1633496273343425332909071174260799578412285,22123705971118730243922261385673293297036399872,2786595441529701806182591654997828965258719907455290391334218463867706213346153800,329672965362850829879835726101773555043,329675236992726438866923208193917588836,17255752241281846790615080805798030827001077034941502196656552456281110771430384363823868156155305,484800654356859102218687952,2700731442916313825178785171386556078364118,2700667639972516149216885788647662621824477,2532112090337593676984046976693954439944025673571747316111250191972222749086923733227913552809123306026258096214004307447,650183310375293385842990735852820033494912865296650160970015512356619139231838946086993580397419112008841092323710463]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 295518995395939187486309720542035637931967843703241565508189707575999632863431785285725363913130925010392181611669227202931878373383331160862354746475554223747919680887444330699746270777538667029802446660948808905393147933732446027829701616266059265522282193315309009107579019496405297310785643245362515632619763996938819867317696537196408100062667870596227284270752627920546784144581809521983757410303121317365673135500487171848945541096724964709459436343485796929167084198813972762558029244463697745393640032339352774359196769561597993556569910509185293462350584915970525216645409354081055351315324621665006463762048927454771486435216427271145049109128781930416078915130708130851643981558126466803126205553725517046425592756876361587428295881070308155421756629511231769834454568687374751360387171005169657478100454934869677171705153681033338532027398167806872647216090948439155358833160804726262818167946267767984862505473302807146997006392093406656089866735120196461627574456102441185032651574314706717987536294445529935283109730507881507604611224223111055585277061466637738045171701082394827036535658660978126928029752556271806276717000764430350302554510142865443146712409934211755179322773547133165137591688911441580855136684605125393045890401119437430968194951487480132080816453393626677794248414884744949439499501538914118515337754031203611733271242454889718490658477466425264983777852412116735039566170107942379022633664041702770814619189748990687947145822670620721863440039691246584078413034936548816065353747748548859666759971850330717002567538787711365263399121044775023497255977563027622458815695177386859655058298445491881645002116593110932415312138391513084115600953016963007117269330293486578299008567659433747771510402431163231969766163723678908511689707435448527297838082010457188367349336979299213834505049090045373581778726332741653895482347345220313100382827710571446217382927381170014286502671925847512512460924351770155424933163572300002224128371520513817495104078015064636385630338866512354836125416061217525026301276027397137947095446463452244451036935592200077704136661798814469560197592958022570280341271032939227239926992766840356230679808030920242419185068026345532814167829088069145220344804340874051294051276413931820632266483829457702260586910921373012916989486797512279029990840101615800172763470321525525669910652851959812367245544371188369039318625610518643452363167519196746887116492324723299789563596019979168553425318323160808611355571854613843803273767124598190678603410670566553651294431708025309102477972951693465463990927938171809197658437073796994765778631793254821066125588189932457044358551695142470017770804946640034875184489004173169550071388176409809695954491332342204682752220565456791509803722629517915940636740972505466578206127645861897354917151800132694489507407875910715107515676653721653467192840961209718270404692772247989123492429985276109750557159066206776316629338813748518891351665130967058898813836531365813267341502730421166889745987830126312216070957)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [60267337113490845043262643372879693096594458358701864802948664,329668097495381627881504835593726694994,249905005630645305594903428385948309080,751327671079381300143742187551607743700505094623696473,135617922992669974086094672957421076075064280001247002214051876093925770282883883938431115200628364901,329671342770082537746201810321670674071,12776008300748285719172212175508065496342262917172655363754,1547501512941655631819786535140562089823844020479399725,199398154735197429860928601628237469515,9101164750077562287827251698624048785055142557861604901990506241732115744009296511009753563705642105174071118,17256302251935779041728783581324065240256781878358862635072200494376425165829609545525717544015765,20743062244045567401853312833076887001697529151023138425541969178649723493973216514805930050428934929554644535577717499860927,329668097495381627881504835593727743950,3397351540578672852865690035961643624898848531788258734358848353867728,101481502951095366482445732318573258199441785842370021524102568531223488279181847243596458894379824783233795379153665613070439837859635962499273190381567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1728533083043171851991834337455969515525792206986608656214214352597038226077647143142155352512869739200926478316576653445594676697461561014433910311125162092404916005778541982147660316005135368493266216387009441085996604093481631207483085594267777819864416708585390877143197402287338448200427220093193565063794461952130961853757188171923638339798788917180022298720560517031155202160447584023703815294394945730651020451610802434404910900686621489119460749411476879283169852950095651177319485102689389988912345110668994357991842309281183957517602080016591548276587513488374682878131531462635668290192813360587721883475921171968247650863983679465291460587824631932400707952239815204179758735580779040085112129321205869341663718549002187293470368010891466880379808023994323480799698005633410444039163128463008043930583917563970132671095142554985382044980279225657578583249519945245583738443556557348675723418334091069594765594267257184204220899783730987068121777871324306325714759980960604761181168854119256236511634836889229479871858030249264725424829782121244716168700065798717088111108233428886647960474181151080269797703355209649115917111670236334867690085879293297100232141313442291656603575956745992904998237067623984482330354126550448522183434670719108047202754276712395534372318560543191967880354699194972245358789211234070973152559303639116738070957274289578616017039704871827453618694690477266874187928167292864939198548428406538660284094258140717554327093546740801467660078818788985746765803267186105345680078226699773275174069086692832138222908885361501174339443757890811724380856920455887963365818456119718207051983244090447919462386909245207033042334247579103421302601133836860124221753592666953768826908514086909487359714754919318988384460486127791470270562775656445496921061672864355731973519682814363508112576761974563361995404419331060950759055674629994754461688602552624700073100508224241098347805915399781448296022414716681016587095638939647786755209012336501211904779543120758067412717162574244029377036708203588043728923530975766313228622791035252272375844886432623678624241259268823901204916073523301025701393202497406651506100273643136260520427517196912014361949009436842752369544207022213646086492447003304021019262531021161728101252508383713030891666475551001205285408254273104618939923258158260218517510729417901929223063872606768352121148312905022394843201343439287493429836573993182195072216207986083515115455089087565275524215855733635962835624876647556269691131392563868096559409681116394075771922991736727798844383336739202274305073318071098175330666961770310547071847074732866548840164031403667085386978907958779916288362320605453401697835567918949334654723060517232580463083112480500058485289211484609745333496309241821563032465306689027491267936949104687464493388723620111471217)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329673127622127659093199117679783843849,11770763109538004475428670007440092314862506571931815778536,2814902813908429049165974065099229397883116,55833742190501677208957829189650716911,2896566593230623144546912490841880675817843,329679131215370339987644606066164504959,186766838109948087407097953179617270154,1633496273343425314772970270781102234900936,900985438742169208795271192782920624634443411546511820,2532112090638445667114741057957781850474224766792400901719493378056090284022092044087510155044463000939402607739843746271,30992779767755925229732102632577504,1633496273343425314771641888988835155646945,751328401830199965595201289394025873053751355124292066,149555026402185488368925382456721807843,41459344951485106241337921411226085,37045439875956804000231,140912122920708284873058588312163424744,751327671079381300143742187551609514912241527158020585,562241829192255202796844191523687410513362441254281992730577287696605375779138745772389230145017008364031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 69377625643502626204075021746278861978715792417395289001338811060372528057890014640479493965236992196475459643514327329888028842033939044092174544974653127605058721428067282441610763718730758744790514362847274323384538791644680620518143835683027433542844965642598968120274689939083125378311275434656287147580808867198227522727242448432114046978368811764245939288773003786250712058750507775428909109561683542733297641790844028592394808703400763038508091117712877425813276737569706433921790689770384226124167175253114770101460303572422472627064068373369701105990358799322927494454449748425046458460461975593488297738460606069244499478447160141285301855400302236050214176107651525714909167736890356863380924755608492325073792278998629088223540246234886668943006417600795912646980177601050548872973555750988111787682221004516129789443440773261626269856261896999312307877649223049584318461586420459655166552814582986695625921011611933744505426012706175020364226861094266154398301460396110428105533319468961430123069296085374327178966367962415029352358175745172541272459422934756949371506262858894373144467246433196358696193700976143627560455166530875955167876596350292584594566166608720444995846669090345557689020815158848388461354923358333134838114517970325265237447902676587172915006036721266134966250408162863962987424717230830909248126801551464924480587198236970801639591113041202867643186624526325348153018942338809169770525764388614402744835328524738890200476309406310564917574617765638398054881820176538941662202836435782351370835007176624300349887695096080579584056307913953200231666463716382368204382877267154355475432835001870468253432302761900574052675258923228503264221392150277268181872724882914400692921551764427140336079769103986777687442657744364756333914021447051987990033915858050337628572350953833807992869926215891238649259496993945677291045413693593135536811112164167046477241635588252528237820038096604963892984171139821051592273513943504982991611865851610289060857072806444631461161589356360942135449540559168600570799843851940469888636808512314687573991620103147329271940297271137621623617973934138027552364042379563715971341830080079852323597822372514396165054526186467887098726998526387613286305631328122612210838601142156858528390396591203560369876006895921410171791129746475984972079539693210302422311739190819964489644422583910756812069482768154069605098959730292616804923228238999581976330189134025381820171933163718345859560681513808773325014772435660075609203253883059294022918221120783945325356927072561215978452819682803099025856869285758705023726600813148687084318864800018375638153900378275055746161296584322430368113673337199909496637222911268760536982140732651120269912505642980889160227478556464194390261045718998308501370831572696985867006042930991879888399462620462735901118135204850930240473887077684189916721861794727860)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [59179767377545468844592,96426042353473640226272527959391495109624083894238692582103601,140912122920690147443773316347740658250,65892404870181389533522116709146038571093838679662483824810587,26612502229795121375705987180403293,1785934792839017548265745150998246533995102,1128539420231766321336581520519413645988427794913270456,167502687746969825766128961917335313088,181247613132942776000294778835436436262415689063267,2696203670101528235383751483278998521688743711030529740174245595552628,751328401830303414092227759957897941909822493971520461,309095714189263387098967414301487042294216890477588007280600528497186471848324179321267926128246521965584595908926422,766325238628845196359845746540897656525703598760926173,1005820050748408631878374614772009533527290992633584611,309095714189263387098967414301487042294216890477588000698180343983027554807025493524752685321572845803834329773743090,463011304218058624810086700597378561702154492200732375789883924592658596483392734810410740455688051388038931013540854,1158079279332720880758093819881776483299964800141798415577871595794014980860094208553189799017762576440319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 44126396670243042714122095019079745998350437132886637471068434239405669905426277702350695685740972582549825394418950566340847765422338377042507528628458002521721684598571544697638311005914740583730500539574692168074699339614532003570748543196691243755865644365291730204649973295700062897487665017145265614111359793869079150109959517486067358382796280098326262582253214268043397863454677958808746762657521723671231559298545872134428231163694382981496982695440849632902677959592953685928969607501235338495896363977762675523720302120179760050180389542820928740602978352967894334471730549309366243506887174839215316623510422821922365026038359014249974618567881777125903504363425615360334409672482320601653160991104661983406417574886164066144209865753539725230034693774339878035408160590029460382712370650898735592034141800271408671038715596326423835952209475946310260038612692136686612930759932176018144101248880014578218948712767635114044991735322094215495590797978756440828858407031964767757037587163879554929979503184609010585588687935463628758977291792707441176752735676805367890449605463758114737385137659641008689484552708538661804931879354227953356990478435030461242471672416394423715473678111986784488481285752625257301116724860324698111530374366514985056643078834308596381669938510933589865588025485432104890033124029498054852530638210441680032478150222296152759611724775026985568947490210354326846688805506795400101580842385313158779822189873490790416794396882055093273036210051821866743974867704314987529494347941850942641611757167387144326694922960509506483254861790082169844539091636193944559730192164641667118639990684056851149063252842266805152752125324081257331884256662583316105574487310115681826336865439812832738120705351835694897023762059004833578096329356376779123946396151083017948170798950530242991918551707605177917023614755075848568280203702335513859666435854453780380851901836332599353718130143956763483150115212529913403689035731132251813916834368326353688347174569921235028735356632668892826184064284756506399945522883524244573456902593233047915452411369374796814521316124840966555451554066073816814593946224762978246912644362640717238334380621492462616769971795362761162402030320737610301433349973791857740745043480847320982507836855499512686662819280059959498695704284684281915923887095042497092788035554622235802005322143866895196066344418341209816170747317252981942472955398461590259115724059398245056692317421664679000695020152275316967177676766114038006979072587456808274772028585824175098019703625750626784771074110164917309691895196512625761076467151595459298998598078771168023241673910620485691107409953676405579497500399986942479441334332433289434374116443322050126837287897997567051728972023758579095158880223038039868427486165419388313568214118566388382781036515090996232651961855978637496540050902181381180223100226892027807983675269443613255952268)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [181247613132942776000294778835436436262415689063440,246701467167770157815124570954715236892716624577355973023120085376502462051432447513074713,5934544170181094965821858195966473242631672309052749782052,12550146196884525232293264534127272815854023186049479825089505963274494402447464673044929947212840,4605885061461677955075612877331481014105929292404472838315074801192098181214615026014643651158765691071470634,319035247015450725451359883978148420651,92450728745524731138657881690561179820553283181673,93547390294870793949479441731888302373175064927347,41216362200273177273371357299252551,22888639134545277827047999814811419154383907207406164989828664524290381773389355392427,6866406204478059493411815941750762856383396989411707166130,3990348572396546957969268246509143156263394052045338239813191970430393,5909937425038883467038402185109180485016033330626499288510,541404747607975161201562491379022442872830799835996540228992081344,1312283015550848863655619528704559545851330,8438462911337139104350621743029701,27720662372565410105040574423241160310468017725362331852664556420689337799,37731410423494065807979420691099492467555772763377441491477092771365668311404479190033286782418326087207284219336,108525953024316566699231591647057325795085912514007,5417327699280912548887572891950274396652877324191972180521671733806594368793344722680330797041003462147607447773412171231,11196286368024002968998808913804989107177627109,329124415483507430701367773548929699472522230248405034465423891942,99530856231334659730454751062475698672255872422105147953811678024566101431972230841908233130836336111,463011304218058624810086700597378561702154492200732375789883924592658596483409073681178396797095591099283994461707760,2122738712018761961341198504453918078770979225336749297610390451797536973948241101971326606847]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14338424334087132009911484547212789256090167174811023962949550507120807814780194088461140167931239054975820740952180856488237502005869263870455513948325429631715609986998251787806042901570049940794793710434897131010264191787499293676534091654092763851375162725965440425541863617804854940536489684400372878217243038660415480077364440855552511162019605542625508653445956508402729625845509379823169797827520373029730492231171228515705211780604334588688366982197248841414458570946916041554820983296825841557951393711448488861587935379907452281789351689659509155926707567848546546472834496879146283617024159781162872141820851309713341913510166067515035262942173888495397546197097290487583695342392818086200001728855216564279668817019927310509119626990335288450449085664309436727837404082181786804992104447621380613284163709233065821606240698013470546133140519487680153545488039050651948538723383383302678942524745270289045991424791527961947480800155314290949430360407845622030919299821807510772016070149096054923501691819766308718730979845878421294528175504903760520906554013296082108987431938495202096649486315206250450161819275936993831257840440476534965889977631686771040510757858375230688171979246717278757588270781791847775658980230259984165595108548307253950388440462828294459490477062522966711195669995159216156563979947333121842653549779443837703220669252882982972999554278406674325017777657580093436178886253993281197287281470236466192629093362771893947715706571405755698978750172316603032977521595749175003742330574693904633553878733963860018589511100655910242672106847305172480515651718404873202644529640979057654676304844581202254035365079090524787516170278197368991155960666515369202131930302471190302576946270628823547098754017416434889483197751207710663109064473918936599428877575463096657748720780952887976014304882767656084940149996153401725731053062131674781407400476394873559778764712328929178368101288099350256704623254795860528231604301555830345803371613572365605163365101955240523478227347758204585989792936436721772818160101649676597554472125172480334982218190931433960646378510560713506871354096570189063436949642983178400548957032622425384302542793197420966948693449305947818498790836931278453779529557756134610292730160848653589648348377825937781790981860084359974686459315653554084247000078922604777055296031313736597566382798386461375061193793991724562721204554917425354838064031310516072132641231803228642795100578448850498274326712604919515509572517912359062333546206485062490931619551524202164118616033076865218435528197945935498217988996993744997032734106691521563003805427320738313411807989676341093228269960917488664393707834998460839566708049274203483887790342222666126564563258454667421891264034116050640081203394505228541809517640687632161591055149978766010699257850711180790496779678314054913641553627744788888684431667209736874866494670428)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [187010536725200100940366440005033059898308742926926321934505550161857086870963081239961127,5505023864872567656498510822139166922100626821308752287541080367875202494915170216321413783521712512056794669,276465658252262371508467101207235846151412817160738550905466625643,92450728674739351461822592096918863313195630894850,6890698620807190303723368754990975564062332635241448054537,21410027668951596394191346324720531321882550029,281815159430835933474880638420690149135,291386396521124147257351953,16020945857166796842801148667114300837141580303687319941892097954703970265817217453588010340753193,3723877189608053087095567916843,99641929076151468717825818643073461408021306004813782291521331,766340950618891154663992320577452892909959362137169716,27941518255663109880749550994053313780479392819615710884790504317734100892,68633035741175382659965945442489996762659059210566205940817581109280447219839858933999359213527211933,30505982130228394749449904517259168,11285489353472046257530441827488306965240618914,5909997299839879846613365721810971086833696123495664590762,53119291154686779274344194738381029597350833056236975211371359207133028283,2532112090638445667114741057957781851324164652793222491479031511102770507497407948688371582486039867613240324451570130934,113561280503,980096303299587274712504596855111580655612,1487753140089340728630926200611382939825194059689107455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 39771762717935323928259589793737221171537704978946831271419794994455424967468214789373361784322524590854912381397329359778231854453544451865447533677594362002617597360224366868670547419653073763971112317282723509832072949670114230995126491855421566776970055319971329485455136407843807603094557969938356643993958342286509113094855799807979067403591739834763826145777655029519537340308149966287694480565413135165217879653280156972851306213325341339861043067106729880158048227742349770710560835398877725622587637077243968793176584280563239091817716318114325388913084897888432820870900305040646567415829974993534514923130040572146683797201781121818578049990045805321787262748737502235945698143795312975695675911023951690884313818266106988178046598267444481205424055017968420756038160642142604566902421655951305450035545517319086357130845892021032148759510230889675242267294528181205806913321434450285428661830668490847258838837310453494830081540184577667501383722984104654383701688786206950603709967897756219340308865762558478617723803179805258044429384529169037043252294883342238347340944721802434226497153475918298283628281489533167259723457244396328884107431369540733313396264598424825769314238291170812155112481678898149060086759332151823926522776485059427160305020344202621709033042860405404277334850574634340682123838406421842173514740032227532354220291552693217968599495915573819245900947846130176656989087293623168510809890778941908780838167662660583061375176645122048739770639695443479467373065081578470502916903161277407875818783453695278733094594235993060725218371204410490527004152970310207328221025095495091461010085373673383391438769379593406627336924304705553794976706525822708122029737963646749535228058361505208807558861789160868567984619416684199378771359776067921454827538610605036324273343112917933545702041403955992818124070252974011132605691774755129454281883089582094361467577080824790159610016346098511553511878672083789594978167410539949128892091360063932623638909191956207283019460348692604667171012224818476462097775796886623870578801261749515845597164221027782682457826971956912912902867117019818815004054044734258152009113032051472591345446528115351173443328884553605977157061415799475788216875345558600640218168814681918142586846154850952953437066773604542305555266335181861802146170587192141586646082742985291055533260948649936293407971152961875927973056347346117095528514304800531926858462499613574039535598794510853577404564892756871646251022472382095198688232061011702213282721638180006116809761880111955029635832327338868790692257423481537938028831953442732205943333203410331777806069504710229217108351170748365270412349951789724402530612976712516924591058775959067557308415524801035266973550495722924192574242377627934953077951419185801028121036406630324121517056964659748730315360741698865225686734784127743125602171872130233014427593)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [210879563265524662845097237534041451125001076404505492413817518731171751424988793427992617,3142496010218084649639559316546913306181345379883523565292081215937663305955942449,19262618235822984539224092988423540043871022704190001354170410276662434973806875476514703877010636511631244054726900456148660301336780860,513830518704249067540422718,309095714189263387098967414301487042397969317967922667416873963757662415465992179906496421577723861753819407583387889,181601035086924843213165114294364278956739004997956,2532112090638445667114741057957781851324164652793222491479031511102752547468716172756811997569895118898877842646586466629,2504635087535698116875325618500884289167743,413061820453128332701142640305024540525005812379742473535296217566,24621411200791088912135513739027124070933733856,4842027617127142868991947414919948751410596330872762009224903167477471951504656906303414368505979548154122940386809848310,1238710359419140463904554141705137127136013524238144934510252058020321487745937640715337614513838083285503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 492959490911286052214612830674552942392772997263385306878627291554468419922195461235300389052054946592359458449354111799881623115451669927983166531645765024079815954710341274652018090187029075821748389193773191012644006627770032612870321522810939281285463039659620430143883186180902791284757446430793052632591703467894666223282100017257764266258324452577830729480596611607444399063277601969998582688650427718991521811745693850715356340426791829950273766479700503690181107232087082793507045439417443475681716068578336986854801724768979432130790229829212204169335188980530491772247426512591989526827815970758657277556884221506717278165185061613675105394260805978008370705714475978504006225536679265588598126860559300417375335305000255349219337687272107876381813869480318549415775519755906837236832075146450511707995515612194674323056866404426520598132691609114363947710116084800948805546171359040237600926891604132671660502992026674084899264835137037587423825495182109562123988369271651830988753103803364052544889099224082202738350410418739245411049092951791770594373520753666713253991351837518576640513650363120414823838882060824351703152046792840843983556845744555941997332051403018116855658067132187797943077041709312918507399763879358186482032028914997419357278522672148302602053954124656516418405633820159309351903259681700179892120966776792415183837218849350805521638399455878857627307135651560461437667156217818230212270095087809536606998236647981651419399409868494555281157299688194767588366331836487893496240200476727189074031423353993618625915967882457725435001475367363043481053726775655534172229489847152491546605185062344235097200870802292782478143644348045988270486226749753131815242684070265104135152678077701755407437878444977443583046351958960406766111381313651521704431337787642354205384713505772197850014472568375584655563250976381380325803161119582682754903776539448277726926051379088249681154155922109051196261494130517099723264287765526814567266845150213874934259534205397772524583320334477909069861921108761771136060754536689210092071079954736105372008679759643190514179181290079393557867051441027078422441377469005531510913266778438098520971676481570801448573788217808574934166091324921090802369649744638994538832095895172230974589724173863324838007314826943251512923522314153981621089433039746805595427428802319800360593048979450317561860446861084222293769726834596159236018718432330286511685388229411080576246707540173338865012398619355050362039390442160892768883920749587572870821966184294104274933009310088596206445683338204807487353365923762773745387339365841091080360385363509456465548602760540698630397061566495293046273256417500004008761738029196192890389342243136586843213866643379808921722121353232003570174811586990232686872077680973387051420582815109649018457121130808952)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011840787713996916020431528462,461387268063904770903757077034352916712779362377682495469303449524727269958185,329669314667782341148637583726712726083,3723874771756197649870732567126,238730696717789377644662859962552134858053677957251341469546552599649314057408744063115919,3676087675176797651804484105125864076021503850292047189336917588725025334217810580,12187099030476368062349411521716872316628379952381472285338,266529767695598123919132492766916387515,10750260579672056728760976734316887177308676799,282480503645017114393978131307567784640,329669233399487385192874699813278982849,68633035741175382659965945442489996785699738623662673259107119079791121905453836009605488584287167214,55636695267561569362673,24502210573399579331113700734214899,12187039165907756749744581270299049036669703138051977913078,68633035741175382659965945442489996762657853810867592867612123678266818173019491438307901250719556346,105444669044549051987194749426366784142594962966330100571381104190999235106323477016191817,4605885061461677955075612877331481014105929305568509321410641391951100464982925199910377854374743781478081464,309095714189263387098967414301487042294216891361011533087372508774676305178484753432580095592253940335208118293210081,2138671971841802854133171694887665406156440367460021747783991098298323572980951299165888752801224529726535548508645204991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 915615040141717163456972850601517428803205215240664755908210371142485673597374357849170175427399813961912336388848207415623957756932696652079574706531967030385504126184570329637242515236934795217754453483190751407659638657208874122228493934978744520295195012062851284186859366183817337530549115244868353907797520518080413105516063453548462750055853421587661387519185667348325856173981640170398880334607367221917213099501705924751248052887567231883204013722208570476267940181767967713242418922642277202018646473981068458648516800682294878093538647554612690442842923130257420632742238214647050709091961739277347938900589061465152359640161617900804141965810630492698545821700710556868221455868987080780832595737598092887260476915790691174612683809656178093994846901460560580604267236783336398313874230094756707635399078047997114378268951266583642609791923231905408178531906832112279390250058724505560449742969812686982887069758385609673525112772585781726901422635199387449574480940533883569134667013356490494260253550644306284231069972466474286028809299293083749352131423259078385786734145684723055855334763080522199239051009258530571217647701030994012830494558247050592902562179605176010505237116632396920405398650288783695421850648407276300199625343033147187443876199468652210545101511804365993443401696046060463897788658059773518613113426276660173811704788650608074338807143261781401002471134847120302890771579868272765781627050925725349626667686809824339979994133621982564135467569151090081789050532570351100130505611839142818398524402020451350965284023634213460353894698707137701717766495703941142059560289910714509377330757160209396995880431442644853840826294605851221723760917537280188915827644781031181862702162665220729152066387144196721422067946992881844833026255435275066326891739729953840112984397057715140162356137498948773635481851641039474835430750406934287084603785496122985740182681190139719627895387038780912704317206624546808860000791935946970549648013104225821694861864663565396417575947420794780909703995743216618812705171562758749010331249908850561320740543375798221325255454333483276123959481382111619534164805500629083024029675985129698111156564796380512691783450018404261434310638047544968404610910562597198290721986456504579163278214535285634980945367949471111313059355864559933187610161745042512894028886073434518926258337654137953675402684184390789715984738172911042256017300506091270514287089411309023402245503016514527441697896729762420189235324480351947648117159791883382853969427551019804939225267997948872453329934728549670786018783889147953066750756837997407941531410905823349063368665873883334376573924677126369084130575917026840718111513351105089338133525945313218704173151130422825680074350705267827007313972115360983250920434135397164446589800167956537348571330305689541510062713781638350177862833491815530826928374624848513495567004398163268072214281473577868657037656623532216156)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [135625565882405398077647164970610172562799767421557824566011571746627498907721973677951932438074238021,751327671079381300143742187551607743700505094623700095,30505982130226770877525063476487298,4763885865754938757151812822148,39025455866747932334549609621365893,1022711928802361826002090261992676565429067611820891694839926400542240926597781953936051250310,40242826342710419728417925237318791,396613204716541692718478024002097018905391605035608926236654544010,272040336780498043990058125,319035490404367178197008325214114653328,80356661854012323722166707313450254021765564016462808264221980,8378056120748948078609123426297954298540437994011495814573887661108293756866583314640068684129729,28272977364398047706155466989257927281771016524722478670713230873196111349,40891873363220617479585527731234295,209003788051641425025703764106371691581550237823576638971256612347,40323530023353199900180033317774846,99636436609138388071202536288144344947812952722805664292414975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4562084626225494583097348792310356761781891442922988477947339082774402905239945118023755288836886324503895140095176364005259565748196180735529694451412943985446237294521497882346448400310517464901880895743431224745100696695102151625861262532159915595593133563128429194970209191355343995872224466059448552255774851822590911770539042799599184570603000191972325676382758647008797196372868493282406268445736007858856219021755293316533545325581997662620236011015808739618126760157730565338324778195756335623550972844408870299957907457721471623506250712757932239925729892446191049185234229195392713706655984146062954587203071527566166006849239458298317645838285432273979411259713661493005617622796958347479796723712062490057801213469550221254281701661609946205100706293979534096867309840450025646866133537606693040353833702497496081579857062482839799367095462416984326005053863302364999836486955132250090383029975075519034048488221724887848924816189799631229357195978278638267203681631792238206867667792253727247676126537369272268253884137991848423207123509636589885331519792723783193598405438673676932866054772013101693857650826636983183757144682201226007360011088181823049410251144901438145463092161279655735170425712048500538658269827841738494366590489204312297700798387087916482398865060483845188576013773901953054215354889252336486880634213968365100618906709612427946910770519044583449280795335871728817262855901518025450663684808221181351374729855293358243253808527749435632149644012638137396289267928205791949006629932444754460168118661734114932969412912551597556339846756792680865876811592018227644123058773837279875149785205222752216998598480866391605095817124180637347753374047994605785383669412961211971621566641503415593907382292564166549373294419575027909036368328797804111001198200700567901221114354663642733473043989160791192579012297149564172508044592122694862812393429681124111470947497123197833798255999545821622036413852590319794031399039183263793957416123504772303298759338365236204093554613888543515195673109218290907388799726078105487842010213325695535892925008718095683384873875890132970576055803270232655258054990248411101771924660403799574703668774746789565230291735009527462726334287044362565841670792628443708545567817321173908512907107707824849840095497651458667111280209651468499145069963232914297681953704232408998537059527446756774910587025219247912236934365999216878170322603589149564118355160957681801832111314349404854465947321580097778503581092378152203230479329722829462663523512953676125766774877493202874616032026087531563345493152520524907592205115140626063745599896620371166512061887500488906152279865377002116740518427771757225858748600688551134551982044152911465486390137241247600127429588285963600048820309674963181142435444485935219809706120450009330365348591344423982065651084770919620724201784226208382233422455429739577758008736617143712693788273628099351071657755889217846662013457694468341965)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1022711928802361826002090261999261998990198720009925268028070594232562596190409437369474328439,304684876171174607630837625,329668097554835395487708124712564959102,1257893369531417499053366290315,38944692687610242995666165464835981,3723874771756395843438709024655,2990996126346934166977589487504,284473939792396946641078647555221759889,17201266180668074366782574914971538,22168095103384380275044569615813099527793551251,84046469850114789919141144896273667358286529832852,329669314529093158359488726065778829206,4922305911053857409689675507609,329669314529125799799340183236946438042,348268120747190697303721903636255614877,3783298311493643231909436434334,1484744640039488741471854957520386981009779830059411362,2387020432536191848845735896995,1110983392521440068053757065042389153111142808952947277442384302306809605924391417400783066232989476300708,329669314529122172579159477174830376869,1257893374549112092664405272489,895966529906862859605636878166484177014008021180943170524713593362223736673733813435749458118770180597676,4922305918137407133994143328174,13350941686434490376794887753821665417246307940103689072917141415974823733767760341193682562688944,1197372493953162497846776390133162770485986347610286001,196739374185465904093413836410226583483,319035490404367177754430598042698655678,329668746621658106478532082114384897986,38944613459447729001544549563115459,25151356602514485575567637347542980,84046469850114789919141144897011609178828949825477,739393418723560342041598951022163062801899873611950031,265862476033365629314187964871353051088,1022711929409460687970960193678029086656571748203186061190613909413828199416861753588444145617,310729504783010739239135186,16555757504142307891116164048938321798330536612799063734267978585647839129336801716654348903655379,2613518133547305250904057360666284664694740,310727143599769304416528341,291386396521231910672410582,16815916231807924118828227075458884258985256919,40242687687380357523985071749998552,329668746621649643997866837304199882714,40242836246230291235576752327108571,265862476112614344452955567487149680604,77463333695759093325622132274786188409186130438109,1682343278554973810899153884948971041852191296661536440767828999276282008463058911,3723877189608053049712171591649,175401249760803626916392456764426500500119993984994,412553492333625302396669299633277236220634839795487750783146128591687384573923,35374939041075038335547141483833316,2700641054682235638388459357188076459403237,22123651519956874349695186672791224497287604198,32454083905771664201411451020650472,196739374353869270913323656240740640746,1110983392521440065567019369845054754585911514168665478423375588934310879791809785218835324452553395120107,6155136711942355149603167055142604222215440445755517183980,319034273459798213832436400037683013614,265862476152228425857535588083494823919,413067848947618419363510588758162235556330409137747648581481408496,303083537579696610379340855451960223729,265865153430296107878031549120664578034,24016086405475827249955857102022643,2177945404639055260999187096408658641692661,272041222224121224682416118,303475654915617949884229623,4892628003063159413461057775608,256320758972250986419726329,2341300879748949969730938755513198412703738,829433938818943040241684831138693505973450164268522570058631358459,167500090479324277924234959525869496316,2613518133628434896572218960049848718075901,12163321419332430598284187105181240751538113231035636000766,721437774313541921305513467350838482020912360585832447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 613002615242162548804614917950517491764749103132942351748399850642807823332553835042569854210866517657338852600793469308866648610734629853215057477345662777308138048478168497956647783978908950673984938346559284461351614343443080065841411526840901929151983021070832972936583832599734521263093169717270354572088837854317479118420192265762480788908209909521690545272180598589297555172196382632302567338319502657537491382459854129248151218769807782518995762953009832313629040747910949584380836266245163691125099627088695950836535782816716698089146303635641088027343171333233191623626024575429743826370343558680284759176369932213163995390583184214813237604306951192939536227422737079480384773497651958747669726762060103887705487685935552866812166067355687211718474322700328737034364900644919282434196058480234336413347093330920117361812442425431543559060319626827426901090984843660813852685566906945786498525533654303801094092043144793185644492475917114047997241273215530128952885141826671943594335224598024217453761255653107101786328809869635875013572749600817594656460351448186322812711583747860112396049574202095148385603656963702883836797957470183898818114783247816922919769069683478910246070984858705400936135887122626251939875759749847872402736205647818427415914995731263056052140193178776360309242191795083097335370684533207962731464019698109995369770539593285846427655800596791396853141559462573168501613787409902830020821457992684556230240360181749675522347801570988150582384937689809705617649937905182347914888704730648690207296530232448668647206728784773256161922808169845492266103356663330125618958578007697118690696613299315725747271497631057661134558088455838861946077432316798937973834250449195756042293040829009704717843439299208811095655383440629208841151808044264187685619749091464222068344062594604344170808669762194572773461362488128568035227746678273675241663684372567323196314755539211721388540818674907093477192206692556161820244008393353559370377621579667982105536292161891189463392712345495728236986985739460783435130963804298568556113349555134022812743448417347010612001023708970543374946034918282867911527129825463307556282344974149996806223986620287870140076837936133766274167307603568762361886439646506766275163220957405104339687599160988660370357336311692606397157947571965530816519454642704608049193493786606962139434370303616960385395187348552014819348988957328291882477768729907116660702756549249287542902048818577842078317144127379040467701266919298011688494958409360367735308589864932964121258536886873084952922126370527200847555737360810420922859483952762121551493524214470292889914888960093000942874152381184997657953699715062911812348195032248448298341749815805759168289985631592274424491056192225408729861247394957631719529643367503494647463359047638618446872884126414141494409538550486909678701315570859011071925488798332421646363411513485859801383861165656429454925419749976331641404411388795588400717005677163360992592267865875770566068958542451005933741809111585823752365477502003869558970844269639495744082275021109692194336757269924726084737496272045800688589649234346771753608387237097593134339596930263640189505921812125134838363221398951001039039086669348957830144738892426608887254900857322163686933)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [289791500624486714044802158846227359744,4763849593108878458807055427602,32454242386275208690022663064135716,5392410625185761119370812015811637191433356378839763079949365063198757,140912204010714481531282717871375132713,32453915531415669491225988136708139,1393956766030350492347527050970499058903086,2482857681396803834233300215789814867568687,11280520173231379643405477437628083658208178264594994047024,17201147261050098693592562513750073,140911798362522408497910272111751047226,160189175005881268994064658795162249275,2618962651174582016758502798075854246651964,1393956764083169827617927935704937435637825,140911798530902808383740701184896477251,11240887867719331390566925671824404297684920390,34806714622039244849686720276998215,383170293290776873897545078451226198637217432358463574,766335835363242156956460672416501487271633223732144219,329669314529129426577015239489002940509,1439853884535406144335527485057859299030799118580066401,3564905548773936153165697197435270658164739084033585362763611653229031327986198658,140908553345369851336995864646817458337,1110983392521440068053757065042389153111142804734489711975996286791821778004495536310621209293608907286753,1022711928802361826002090261992676565772370558948427647291059442898051823667515069931928529126,80353180036117559917184649023062911466312287879195847628958009,1022711928802361826002090369867018830078675064502099230907190123205302077263650132608124299655,16020925481335627979792284162479697915004454179375087649580923072387237700844453376841092253723082,16815916231807924594203249004094567385797863918,131243421543101464410428742751367232560839738620755098257833131869078230256997945456268740323587500542,91605277188712036400549252175981271405120580538438636693629439]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 150221584125130027770486312513900903061879981507412142541834230419218629188983860283862881610691518295583042706574883749065174672207582485145333812119781361806587319098197373597293934902645470254690833404168714727587266418827885463171384721630448849468367856148300695343194448380597689579226242986699406377335838081866057544508224116826900226264802068214621634972033921576327748087314869753443073111633040316533802431548542666828228280203271711191640118799813603835893826285268356917363224490136106726022636755214103411807005382648544063200375118052457440928959171427052232168892269616701388612218959130620097846712786280101152012383459873097812768476148578933539034861078152848487758459210608541120338713269123543201307535013190617066474117559889036101447740262776800008711789261229187657420339325224622316535752871638069887548901917385256513425032609200959169648839594832538304894176443024302383954854716448842127617520605019593903816668070851556947647846300737867422327255265574665599074382044784344932433662815396548723497661906523877902993313572303827061510070028784086452410141628944938542549459873307352167066986591712531802643166171973028670842387256940529571790391948825169492866441066004024434488210058463193966322864469013323985547380009798322660656405036571511232020024162863611129355624484836253903451687268392795983992860229624989929481057936513846487811263195766056892213042305000251350925628159546899424817821548076982975048836245960913526278534900474821015648287264438338989578529859752600096076236903497302480539400441763665132234941033963843634462668674937897475095744770976569002892600040919019121866350789002119277552126081972853320879813986915327600444782629030516109855397656966535912306255829906142367907181437233980991613093973862319782776127635078318962647509421868096482902889310759944973000155945061922021126721684109359190390076491680337650504314551487131712507174393190296315953259267061017223388341801073039525113053917634320456673794461314928949507394706844472801670979551247088096449439892005699189720612096848243168872757075579136603197207825838573615854354163148647716301560743959098482526175008812373661911073847689533526488198697425139159895220083932579773453157724769071723233149607168547426088761564611786307165844489759184908788433240000902415044746893619216573419940490025520008987354214185938484399154146490400435039278208965325299795474651245199321760507106900933636147790240152458243224671388741635082227057337283052750173820775814232183767283304703112872382485930469070594250339327336215464298829825383130048646604471046845383434047229282845788842006616381297654216921911111715732574020584350893283169943197639504871567575987420973806046965751613469468121861697799098614370429449078502650305146738378129845115197114912639474217279247671996721184663987424203565499224265337363914158694483609235341804104401499932494166056847218164436808085651062141309420740447897162853555219152361917074780572266203687530407330210095761484932144046099841106889576860567840282492160351658963470452100242793994277857017190200674010570642)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1860302161371440572114971040654742258892441841735014018107874642132701969851198328]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 377 s13 10752 (Replay.Compact.unpack 377 10752 131544253851923093058550541409666720283046650158095750548374006990630418947744408241901371057539445661142043557993161436726826161722151276217193214071172219978743572029603542201630070498311855504510882748266473361485834959016424493564067499736128110479863904003695568548777762468025058040816882219214139425818186745539881079645063259159254877914770620339367676299385003102488455550221100428311699668841436434753449831385015251809238410374797305785283883504686041418753212681677547973054309851976096298576192912967433090722058281478217252383157667711673026377795081370440990794150013275516247364921307285239158977241383396394053900750067158516116462169542511984888358981655552434366753321377900055614809239486021021562737123034346039772990258606764335359082737931986367976686577310861795387846769409538038014839546128436614555450586669057264641066503710960836900335321465216884415667655259434744030431851860612176433482854723241941819729975670728422574820328425743144263532274252531716157765941205641218473239864325194484651352668319007844298608398762338610886060244377151030890004612139075257535263245210038239864665248290103443515869350040109915701279848352798924303005113514392460612245036049700778998855262709442988505445516102319778620980685054424077479601456190615949236392968654962483502079669822997232562726831813882906992146050807265345776831570254635793617718125375221998393209752867746215421288600890863383358848305485940973309064918057763494539786466350416345504849810103217437338476170466376088302218104333654583874327697934776291329730724933892146675393055512438028114244741289124038376370828404947547078295035808881239942869994995810356008713018490563724536872001321260222757672229241462019158310785816953844794062184261953700751119072592509338951493085657819976537770906808123922614747061020929176640121881857605921614471759086339932958162826114538485500827936326460331945882907464523882460122329708804580812764992320495374143091650893531864054417813594671542021441953943953242071248114192966545208891990416133134718168667900631376428864103559687876571492891690320087460672290696636114228269802207402690666623390192150092638316024124934354256548)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036752401787999953062405869604503730900559142591177294589587502718320648 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11128
  rw [show get s14 11128 = 3622036752401787999953062405869604503730900559142591177294589587502718320648 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036752401787999953062405869604503730900559142591177294589587502718320648)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b106 : f 106 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036752401787999953062405869604503730900559142591177294589587502718320648 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036752401787999953062405869604503730900559142591177294589587502718320648 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=55 ∨ z.val=65 ∨ z.val=76 ∨ z.val=84 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=193 ∨ z.val=205 ∨ z.val=212 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b42,b48,b49,b56,b61,b65,b77,b96,b102,b106,b112,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b42 : total t p u 42 = false := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b42 b48 b49 b56 b61 b65 b77 b96 b102 b106 b112 b113 b120 b125
