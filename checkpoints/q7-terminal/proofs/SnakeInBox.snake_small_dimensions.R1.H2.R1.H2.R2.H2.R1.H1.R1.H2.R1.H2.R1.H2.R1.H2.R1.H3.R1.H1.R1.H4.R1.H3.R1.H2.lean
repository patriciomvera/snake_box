import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4374799) (leaf 18143082831885)))) (.fork (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 4342037) (.fork (leaf 47830836387863) (leaf 47832447049751)))) (.fork (.fork (leaf 688339999733990169691568619526) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))) (.fork (leaf 4325655) (.fork (leaf 84116465000473) (leaf 35737953378329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 51129237069845))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078338053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287)))) (.fork (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 99509627953173) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 65424767508519) (leaf 100613300363319)))) (.fork (.fork (leaf 100613300346919) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 59, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)))) (.fork (.fork (leaf 4276537) (leaf 4358457)) (.fork (leaf 4374841) (.fork (leaf 67623924883483) (leaf 35738222026797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356228129) (leaf 35738356162593)) (.fork (leaf 35737953509409) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 47834058006599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 44535120453701))) (.fork (leaf 44535120453641) (.fork (leaf 57729796874249) (leaf 57730333745161))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 53331750412361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211027) (leaf 51132995625029)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 4342101)))) (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 53332287348821))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 53332287332425)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 67626206978075))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4342109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451415) (leaf 69825364418639))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364418591) (leaf 70927023611999)) (.fork (leaf 53332690051153) (.fork (leaf 53332689952801) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (leaf 64328209031205)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4309349) (leaf 4358501)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 906244043975736062012593651758) (leaf 70927023743087)))) (.fork (.fork (leaf 4260207) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (leaf 70926084186217) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 69827109511283))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975260759) (.fork (leaf 69826975162455) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528440295481) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243532351) (leaf 69826975227967)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 4391295))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4538759) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 84122371432581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 88520417992841) (leaf 88520417992721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (.fork (leaf 4522389) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122774183961) (leaf 88520954929289)) (.fork (leaf 88520954912905) (.fork (leaf 88520954912793) (leaf 119307280490521)))) (.fork (.fork (leaf 119307817394313) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521357615247) (leaf 1025081454921766890906921844766)) (.fork (leaf 4522399) (.fork (leaf 88521357598865) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 92919941079177)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 105015105904687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131403384971407) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133602945163315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974323) (leaf 99517816021045)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 105015642841255) (leaf 135801968418983)))) (.fork (.fork (leaf 100617327796279) (leaf 135801968418967)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 136905775063223) (leaf 4407735)))) (.fork (.fork (leaf 4473271) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 102816351084699)) (.fork (leaf 138001260044443) (.fork (leaf 103916399665325) (leaf 139100906021037))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125908377247941) (leaf 117111747289221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 122609976598727) (leaf 4407751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))) (.fork (leaf 121510062301381) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (leaf 114912858267791) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 132505178595473) (leaf 132505178579089))) (.fork (leaf 1148880900271092483463989821520) (.fork (leaf 4489681) (leaf 120410953392339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133605361377491) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 134704470319253) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4587991) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 121510733373595) (.fork (leaf 122610245066907) (leaf 122610245001371))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4587997) (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4588007))) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716275))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 141304224751861))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 135805189939383) (leaf 141303956300021)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768221) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 4489729))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 99516070404121) (leaf 138000454344751)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 11677319179) (leaf 11678081070))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021515) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) :=
  ⟨⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) :=
  ⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696))) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203))))) :=
  ⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107044899) (leaf 16107462768))))) :=
  ⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196))))) :=
  ⟨⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 16107044931) (leaf 16107724912))))) :=
  ⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236)))) (.fork (.fork (leaf 117661435084876) (leaf 123158993305676)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916))))) :=
  ⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 47 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨(jointC h 42 0 47 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 2891915)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3350667))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507))))) :=
  ⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 17516593168) (.fork (leaf 20335165456) (leaf 20737818640))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 1 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 23019520016) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 38 0 (by decide)),⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨(endpointC h 7 0 62 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30938365968) (leaf 31609454608)))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2629779))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (.fork (leaf 4071571) (leaf 4137107))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2482211))))) :=
  ⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 29462216750) (leaf 30938611758))) (.fork (leaf 31609700398) (.fork (leaf 33354530862) (leaf 33891401774))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨(endpointC h 22 0 42 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (leaf 28925394996) (.fork (leaf 30938660916) (leaf 33354580020))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891450932) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3776579) (leaf 3776707))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18322391116) (leaf 20335657036)))) (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 24764842060) (.fork (leaf 26912325708) (leaf 28522938444))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 33354776652) (leaf 33891647564)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))) :=
  ⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301729358) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 23691165780))))) :=
  ⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 20335738966)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 18322554976))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22080651360) (.fork (leaf 22483304544) (leaf 23020175456)))) (.fork (.fork (leaf 24765005920) (.fork (leaf 25301876832) (leaf 25704530016))) (.fork (leaf 26912489568) (.fork (leaf 27449360480) (leaf 28523102304))))) :=
  ⟨⟨⟨(endpointC h 47 0 22 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 35 0 (by decide)),⟨(endpointC h 47 0 38 0 (by decide)),(endpointC h 47 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 55 0 (by decide)),⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 62 0 (by decide))⟩⟩,⟨(endpointC h 47 0 7 1 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925755488) (leaf 29328408672)) (.fork (leaf 29462626400) (.fork (leaf 30939021408) (leaf 33354940512)))) (.fork (.fork (leaf 33891811424) (.fork (leaf 18322686064) (leaf 20335951984))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632))))) :=
  ⟨⟨⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 26 1 (by decide)),⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691395184) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30939152496) (.fork (leaf 31610241136) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200))) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380)))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 26912718972))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 33355169916) (leaf 2236662499016849)))) (.fork (.fork (leaf 29273573) (.fork (leaf 31370981) (leaf 33468389))) (.fork (leaf 29666789) (.fork (leaf 31764197) (leaf 33861605))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(Wedge.Glued.chooseC (x:=72) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=72) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩,⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=72) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 243030466705) (leaf 260212433041)) (.fork (leaf 277394399377) (.fork (leaf 2238861790740629) (leaf 29208041)))) (.fork (.fork (leaf 31305449) (leaf 33402857)) (.fork (leaf 31796969) (.fork (leaf 33894377) (leaf 243298836629))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.differentC (x:=80) (y:=72) (z:=104) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.chooseC (x:=74) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=74) (y:=76) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩,⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.adjacentC (x:=74) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 260480802965) (leaf 277662769301)) (.fork (leaf 2241061082464409) (.fork (leaf 29273581) (leaf 31370989)))) (.fork (.fork (leaf 33468397) (.fork (leaf 239809142937) (leaf 256991109273))) (.fork (leaf 274173075609) (.fork (leaf 2245459665911969) (leaf 239272239265))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=76) (y:=74) (z:=106) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.chooseC (x:=76) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=76) (y:=80) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.differentC (x:=74) (y:=76) (z:=80) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.chooseC (x:=80) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 256454205601) (leaf 273636171937)) (.fork (leaf 2265253291425989) (.fork (leaf 31731481) (leaf 33828889)))) (.fork (.fork (leaf 33894425) (.fork (leaf 243299262661) (leaf 260481228997))) (.fork (leaf 2269651874873549) (.fork (leaf 29666849) (leaf 31764257))))) :=
  ⟨⟨⟨(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=76) (y:=80) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.chooseC (x:=98) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=98) (y:=102) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩,⟨⟨(Wedge.Glued.adjacentC (x:=98) (y:=106) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),⟨(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=102) (y:=98) (z:=106) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.chooseC (x:=102) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=0) (j:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=1) (j:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33861665) (leaf 243030761677)) (.fork (leaf 260212728013) (.fork (leaf 277394694349) (leaf 2271851166597329)))) (.fork (.fork (leaf 242761900241) (.fork (leaf 259943866577) (leaf 277125832913))) (.fork (leaf 2274050458321109) (.fork (leaf 242225062101) (leaf 259407028437))))) :=
  ⟨⟨⟨(Wedge.Glued.adjacentC (x:=102) (y:=104) (i:=2) (j:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by unfold Wedge.Glued.touches; decide) (by decide) (by decide) (by unfold Wedge.Glued.consecutive; decide)),(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩,⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=104) (y:=102) (z:=98) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.chooseC (x:=104) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=102) (y:=104) (z:=72) (i:=2) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.chooseC (x:=106) _ _ (labels (p:=p) (t:=t) (d:=d)).1 (by decide) (by decide)),⟨(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=0) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide)),(Wedge.Glued.differentC (x:=98) (y:=106) (z:=74) (i:=1) _ _ (labels (p:=p) (t:=t) (d:=d)).1 h.ord (by decide) (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4309263) (.fork (leaf 4374799) (leaf 18143082831885)))) (.fork (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (leaf 79720028971023) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 4342037) (.fork (leaf 47830836387863) (leaf 47832447049751)))) (.fork (.fork (leaf 688339999733990169691568619526) (.fork (leaf 688339998553290462583100424198) (leaf 4210967))) (.fork (leaf 4325655) (.fork (leaf 84116465000473) (leaf 35737953378329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 56628003266567) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4309287)))) (.fork (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 62125695672337) (.fork (leaf 99509627953173) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 65424767508519) (leaf 100613300363319)))) (.fork (.fork (leaf 100613300346919) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023577) (.fork (leaf 772530199529254877038446444568) (leaf 70926620696633)))) (.fork (.fork (leaf 4276537) (leaf 4358457)) (.fork (leaf 4374841) (.fork (leaf 67623924883483) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356228129) (leaf 35738356162593)) (.fork (leaf 35737953509409) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 44535120453701))) (.fork (leaf 44535120453641) (.fork (leaf 57729796874249) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 51132995625029)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 53332555800661) (leaf 4342101)))) (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 53332287332425)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4342109))))) (.fork (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451415) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 70927023611999)) (.fork (leaf 53332690051153) (.fork (leaf 53332689952801) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 64328209031205)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4309349) (leaf 4358501)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 62129454243913) (.fork (leaf 66527500755017) (leaf 62129454227529)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 906244043975736062012593651758) (leaf 70927023743087)))) (.fork (.fork (leaf 4260207) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (leaf 70926084186217) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 69827109511283))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975260759) (.fork (leaf 69826975162455) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528440295481) (leaf 931005867666333555936184696888))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 69826975227967)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 4391295))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4538759) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 84122371432581))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 88520417992841) (leaf 88520417992721))))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 114909770817553) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (.fork (leaf 4522389) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 84122774183961) (leaf 88520954929289)) (.fork (leaf 88520954912905) (.fork (leaf 88520954912793) (leaf 119307280490521)))) (.fork (.fork (leaf 119307817394313) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (leaf 86322065858587) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 1025081454921766890906921844766)) (.fork (leaf 4522399) (.fork (leaf 88521357598865) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1030033819615609698666218127392) (leaf 4424097))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 92919941079177)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 105015105904687))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 96218475782191)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133602945163315))))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 99517816021045)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 105015642841255) (leaf 135801968418983)))) (.fork (.fork (leaf 100617327796279) (leaf 135801968418967)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 136905775063223) (leaf 4407735)))) (.fork (.fork (leaf 4473271) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 102816351084699)) (.fork (leaf 138001260044443) (.fork (leaf 103916399665325) (leaf 139100906021037))))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 118211393151111) (leaf 1124119076506712518494186946630)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 122609976598727) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))) (.fork (leaf 121510062301381) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (leaf 114912858267791) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 132505178595533)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 132505178595473) (leaf 132505178579089))) (.fork (leaf 1148880900271092483463989821520) (.fork (leaf 4489681) (leaf 120410953392339)))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 134704470319253) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4587991) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 121510733373595) (.fork (leaf 122610245066907) (leaf 122610245001371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4587997) (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4563499)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4588007))) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228109365533442170262822191216))))) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 134706483716275)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 141304224751861))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 135805189939383) (leaf 141303956300021)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 141304224768221) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 4489729))))) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (.fork (leaf 99516070404121) (leaf 138000454344751)))) (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 11677319179) (leaf 11678081070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696))) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12080144436)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 113263388508236)))) (.fork (.fork (leaf 117661435084876) (leaf 123158993305676)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 123159664394326) (.fork (leaf 131955757547606) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 2891915)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3350667))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 17516593168) (.fork (leaf 20335165456) (leaf 20737818640))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 23019520016) (leaf 23690608656)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864)))))) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (.fork (leaf 30938365968) (leaf 31609454608)))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2236563) (leaf 2629779))))) (.fork (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (leaf 3596435) (.fork (leaf 4071571) (leaf 4137107))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2482211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))) (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22080241710)))))) (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 29462216750) (leaf 30938611758))) (.fork (leaf 31609700398) (.fork (leaf 33354530862) (leaf 33891401774))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812))) (.fork (leaf 28925394996) (.fork (leaf 30938660916) (leaf 33354580020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3776579) (leaf 3776707)))))) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18322391116) (leaf 20335657036)))) (.fork (.fork (leaf 21543616588) (leaf 22483140684)) (.fork (leaf 24764842060) (.fork (leaf 26912325708) (leaf 28522938444))))) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 29462462540) (.fork (leaf 33354776652) (leaf 33891647564)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 29462478926) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 23691165780))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 20335738966)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 18322554976)))))) (.fork (.fork (.fork (.fork (leaf 20335820896) (leaf 21543780448)) (.fork (leaf 22080651360) (.fork (leaf 22483304544) (leaf 23020175456)))) (.fork (.fork (leaf 24765005920) (.fork (leaf 25301876832) (leaf 25704530016))) (.fork (leaf 26912489568) (.fork (leaf 27449360480) (leaf 28523102304))))) (.fork (.fork (.fork (leaf 28925755488) (leaf 29328408672)) (.fork (leaf 29462626400) (.fork (leaf 30939021408) (leaf 33354940512)))) (.fork (.fork (leaf 33891811424) (.fork (leaf 18322686064) (leaf 20335951984))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22483435632)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30939152496) (.fork (leaf 31610241136) (leaf 33355071600))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22483501176)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200))) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 28925952120)))))) (.fork (.fork (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380)))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 33355169916) (leaf 2236662499016849)))) (.fork (.fork (leaf 29273573) (.fork (leaf 31370981) (leaf 33468389))) (.fork (leaf 29666789) (.fork (leaf 31764197) (leaf 33861605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 243030466705) (leaf 260212433041)) (.fork (leaf 277394399377) (.fork (leaf 2238861790740629) (leaf 29208041)))) (.fork (.fork (leaf 31305449) (leaf 33402857)) (.fork (leaf 31796969) (.fork (leaf 33894377) (leaf 243298836629))))) (.fork (.fork (.fork (leaf 260480802965) (leaf 277662769301)) (.fork (leaf 2241061082464409) (.fork (leaf 29273581) (leaf 31370989)))) (.fork (.fork (leaf 33468397) (.fork (leaf 239809142937) (leaf 256991109273))) (.fork (leaf 274173075609) (.fork (leaf 2245459665911969) (leaf 239272239265)))))) (.fork (.fork (.fork (.fork (leaf 256454205601) (leaf 273636171937)) (.fork (leaf 2265253291425989) (.fork (leaf 31731481) (leaf 33828889)))) (.fork (.fork (leaf 33894425) (.fork (leaf 243299262661) (leaf 260481228997))) (.fork (leaf 2269651874873549) (.fork (leaf 29666849) (leaf 31764257))))) (.fork (.fork (.fork (leaf 33861665) (leaf 243030761677)) (.fork (leaf 260212728013) (.fork (leaf 277394694349) (leaf 2271851166597329)))) (.fork (.fork (leaf 242761900241) (.fork (leaf 259943866577) (leaf 277125832913))) (.fork (leaf 2274050458321109) (.fork (leaf 242225062101) (leaf 259407028437))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,513829190448619188720340998,62721974620447916003343,29856974738307892275596510602104849,1862084285640941804983915515925,29856945013238511299420266272559126,249914984625692740376979467474434691095,244597423605448176702958263867608043552,244597423605448176703030374238472605729,29858083935002714665165517558812708,249914984625695158228834904699001540646,1644360053834124907879560590187592116539432,200727545178449032575217684647669960747,2535586541190792238241093783596,19554312888324648241630495320215609,43974660955555465882030788471492666,252573765106094788093570493781053444156,2795589178279578608743152335584827031729545696354209435712,42512821916204311943080085215842369,180786690887057399296261342489443831875,24502874215652749248897149037776964,2341300876828104719811335405163223560130629,180786690887057399296261375476134842442,4536095224758256227553485590603,32886730854116157514563312765433374896712696565839,21499263328153734357297804206232538791470895186,4496476306026850073976747790419,29856974738307891843248747082846295,329669314529127012267222960764056244313,40161567950068951842328705229721694,334986226631124635566015799560618381407,233962301564917945434038904101108486242,180781498580256658232740009300354928741,43567269502090665129625028923592807,252573765581478272060221599536183152745,244597423595527730689204753130610757742,233962301555033768375663631139632320624,142012026993,3169205089899514502266808701042,334986226631124635566015735788138664051,140940972148,145237708917,110339657847,3644650234838908657026756776056,36602663981582066421882,1306811905249702041557340940604628504842364,281815159004971260743622292214492958846,3644650234838908665822849798271,252573765135816230549585931148931764353,337644682622678749505226878858565652611,147387617412,233962301564954217193286210091148644486,42269670743487100654289191162679432,29856974738307892383682901658996873,2308629782568823610469485178274284269998218,149531234443,129667010700,139865002125,212692057483959033993285391561339703438,29856826167367962444069992996016271,212692057414605377573633345066795798672,3347527697054309484932488564881,129667797139,146311647380,281811264772426257750606996552715341974,3644632100508856551023087980697,142011240602,285803329829589708031888176537700602012,329669314647975301553575518833496035486,1484759985806680735895459857299617038740705919328587936,30506011848043778176203174583111842,26854801702185222375792807223038116,304675872088281061843701925,233962301564917945434128989302559871142,249914984615784383621548223609961156776,212692057929625910616795628322530791651,329668097554835392535778668967513034992,233962301564954213651349200758264303857,6154882267793533346930356730734165266135311712500276597008,2206991148294064896001969964121238533673771585601999573269,224372795199554604014988718014668464040861954047813791330926313481045805207893,3169281252668872079474821173596,25962752021863400093065534578921830,212692057335377215059369014069516308840,20528264717921630841987060077302156,209897900526997877059850313958497551295376584864930277537623050993093381820842,209897900068668910690945510212905365000947519310068925939239517335151915930055,281815159004983351034998308820271501773,165503815042186733374693632004379283940,1355806587887077273689128171594697410286053,34401264525765547754731697400451567,209897900068662327868903918269583975639930946643546148677586663145439771070960,209004190203027195483829063202642501465242642108880671530757198321,265862476172014914599720371987679810034,8311269857734325866584694512074957551184822170218124305096971035487970454093216801538108339360252,64283627807347119786002269123292114551378572691623644980875775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8815254772890364778088939166828088331338869362980170991257277591033052990531200669166770267965677592059267642510428953524183412082867060334351822847364876041049217615133106359356752510383066655557849350905070535856784335273196871694997841200946508841315941479922222580943998278027026609674610740450210019095435308301356302517283160522258665303472444278189891493982675178736524853377955603846847679081467372449263116911483402163445442562481399584501621260773625645584880591046072456182695913152955242919858502730300125055448061632132102859186937788813360702556578858884264621446555187240946257887804497046648165089172628332642440800540357911764305673872604213854601000959662215109525172914787516973364716539980270530270045194366447644504606208066278352378038284016967191554414073894124592527175859079170492344819635693215915043531423713320004685151285109008030815284103632748191719030811075390109263522086557118440723423369367262387073168823781647607647952167988713724567327089179366464785545785810764340876523444800434365274688572515096109972000597078101423732763582101255763284049696373990815117458132425214403333195977353342651483754555904944845735010131694533775399061435025853941919654975756383900731464332638711710571503697883649498833321037816597354843284109491208643862326319480951734473708418263092731231883973108501830040524050737209410705802736854986576323215475700952582187723210966839423899884734529403117053879316145847933452637634702909840938636237134313876694488638298661839714869900488110485643727537401424384730921045009522043510682843901056602628084788154508593587603185152120064166648703991004660094557315426944962277695736950616411862866131687609684998135610716495653470049459099141205529899223053596314793335887972052811240939938960197231204137137009477296384734343026975778569871236367685816559021565169345884506353169519686370639780905498433220653740552093673754496601647179054048708612495689479933744880819336489818875869290923983717564539189322891982558530350006823555796052677180472605780630564564263768890557859362029876955726468885793897070973858874983205002376557884436695917008558946970922093217018849602448664796268757474637074250258364928472799863122789346396800452327384976299692261341337926246630261320942468106915692041577876641604073428974566641960417841010664586233974062239562557398301075991207979828047902191175282899029229644597980560045660368990854860359261777125727750374250563311884083871238206719620037896568430130490340969212894180811607888762169672808655343579099613038712503539774377649873370790007413502796372380442174503981333300149229454609745227518712735529143426910669818924495885328213557367158995133806793542099107212397450949762907266197286601964766965761190812301123330131176681267815873611015505067783511162992351961042034968843033061049294089052178755843498448023673525321717314698487394644378794092246915984353611840618181499555813735435802610491371467715556631611540380177097302476463689358616636536561441892791592088531030587448628119950810801783940400536455376959862619471752277204173116118182990741145913062176508173432194251001539971071391397719331447141212036823673575101044645350856448368592635280503635615516462556379656554589041968389381824907986512906382)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264519,2308641084901010426155525582032168899842633,751328401830199965595201289394025873053751355124290123,43242750948432238402841872903017037,40242836246231324739649032177357429,285803329997958015855437189731939979897,30830530399284353119650688324735610,22068687928586473165158954358280831,25962722349988821341376621411570307,265862395022569459364472591800288678535,265862475835286759219624245176182510217,32454242362093741088905258800255628,2003742094175831478059071972453712238383760,25962752089563983969351706162401939,309095864624440290255015109626097094126992086434771838287440708077061589244429178413554735595189829947746359548416661,271179956122054270383555546618413191830,271179956122054274810828167504234025623,4912455596463784758257670165145,233962301564954213651421275946368668315,212692057414605377573507233281307841180,25962682735907564155164629111149213,37321971159045143031472553543996063,29856945013238511299404873109770912,309094361428733471266356835929932262135226940271561009339575294361915958060906916480867344245600124863869383897879202,25962603507745050016945417319125668,289791500822561956476607493682885169829,2341300881777161219535163002771723456516774,149533594279,34887794776707811614253449079100075,244597423595537402833829644264231375532,25962752089563983807211123655053998,41657524977320113908159717963498964063937754141364,122047429718497046194311240301905140033911867413177,3961659608259324773984574608060,253903155380969617994779996591278756541,42594189297145527381072347183256255,281815565128544398711162796566763541185,244591987919657472650655796081387279042,4912455596463820795857493037763,1247606454128404943238361185163913220352555050375189754348243787130097871807222119746431851753324538860230,44542568424457712653901311507501768,200727545010123037155373195676716569289,1644360053834124851059899494347431228150474,41945152189828673927506035142103757,20908427126314314706561038030829282039640931152194557478442484931910384693200873936133757314369233184835421699410567377294032,30830976061325863755319075577107155,30830976061325863755319076650914518,2693952182760441666778899550937,3268289863133308068728265839322,40242687689799242288995239051301597,291121134486348403863161126539186868958,34400779250852148744550678072136416,200727545010068633427437175704557556450,1229688496190982509553901646919365666127581886397312558069043874322387536837780832183384831807151681934052,11280364530980378038400388012060403033425221266563219854057,305741587804222453912633502745214980843,2911758290802529200292499755756,233962301564954213651421278145123488494,2373977959347879584934389398718513078211313,4476666848432088471460024292083,200727545178486508832921899181491557109,2674044785497858175912212894454,904031575804392245143645056591249485087655456158094072,24502874109260193320881697697501946,24502874215648174456366869068976891,265862475864968302991017218532130722557,309094361447088181069542788420533338520103227019293902405247179461256979850675350120650650392060472564362869787955971,265862475865002157194043504385235358471,380176407275923842260080016913644009504578146004177673,180786690877146625427060612515202601738,2532101008824184569737058193643295608355790866063711497042980303951869381898633593214293538712569861569231350472728744718,1644360053834124834132871930343372253205263,30506011845625926320801136804270864,1220729517222271292713128901707389018160790694979387464961524816492240546167620282890682393233823532946194,30506011848043778158188776342065942,25962752096817538833002882751959833,42837340469862738669863241236419360,43486615319706200879726026239841058,1227448751448804705344801228549094350995155631471091413566224783795131921781160765726825025713638354293542,1236407730417515922187030997671368128107642213460030011705824740198987089265881409508348535686724782756647,44461359499843887198057040104985385,45110396607160740651623352146137899,45110475893359959425771834543510316,45434994447018386152554990564086573,138791064366,138792375087,138790015792,138790277937,138790802227,138791850804,138791981877,138792112950,138792244023,138793685816,41944676733798531495709248820712249,41944914447302065171209562179834682,139867362107,139865527101,139867099966,42269195287456958222492404841288511,42269433000960491897992718200410944,145238496065,145239020354,145236661060,145237971781,145238758214,145239282503,145239806792,1211770538253560075869442108674818111902608722419435361789843961514677201868339544620337811860978825007945,1211770538253560075870899132585115241048304112990448866821924860088385378682899639109158883260737104483146,43893452030941640426186517068976971,44218049870799285927118155486925647,140938875728,140939400017,42593713841115384949275560861864787,142011306836,142013141845,142013338454,142014452568,42918232394773811676058716882441049,143087670106,143086883675,143085048668,143085179742,143086949215,143087080288,143087276897,143087539042,43242988661935772078342186262139747,144159773540,144158790501,144158724966,144159511399,144160101224,144160363369,147384472426,147385389931,147386504044,147384996717,147385455471,147386372976,148457952113,148461097842,148458738547,1238647475159693726396131416041639443240068468386251156208643830726242704322501475964908341780238110397300,149531956085,149531693942,150605435769,150606222202,150606418811,150605960060,1256565433097116160080590954286186997465041632364128352487843743533953039291942763527955361726410967323517,1256565433097116160082047978196484126610737022935141857519924642107661216106502858016776433126169246798718,42269848960903835281478738002482047,43243404621879115461828206064210816,95715125482267576583578257244383515521,41945587930209488362755018442871682,43163225779453746131677400647472003,42919836864209926086590033632039812,42595338120010274713030112283136901,44217594224227918884573400583508870,45191149885203199064922868645237639,43893095480028267547037878207058824,44542132587345121000604190248211337,45191169694661974454170502289363850,44461220852975272587126889360790411,44217831937731452542039522345358220,44785759216092179555256897719178125,43812342201985809133755960339600270,44461379309302662587322272380752783,45110416416619516040888584421905296,19148456740462739700920826275926929,44217990394058842542234905365320594,45435014256477161523720047385777043,45435034065935641765066899723588500,4928182630707567498495693723,40965888174171163283062056981405,40371667275053042449159209653153,4937854627704418876915487651,4937853447112780567317877668,40450900274451248923580901790629,40807427011078100850341220881319,40965951038314719992515594982313,40886650339069606283747493712810,4995881887318973909043811243,4995890741756261231025886124,40926283763730436327334107190189,40926327285060590972342550827950,37191878787283050468271,25963197756440607443559670334100400,40242836246231619887554211526120369,904925508575200899024165267495151040088628869895872454339832003010544641451977850927874342899175630410674,37159692081219635016118158491751347,1043789682923993106293830703592656096593922294445626656089986459518076381878397760286765718633257740899252,30830976061325863755319075576124341,40242806545342526425341583993115574,29857420399139886651724736125899703,37322020676646271670718814619046840,32291636424574613711617968346076089,3169281252668908119266956415930,3169281252668872081673844429755,30830500677841897104213320446415804,3723878398533908730527935632317,3723878398533872701730916668350,3723878398533908756916214698943,5070913132336810622118589895616,5070913132336882697304813867969,3763492480381300689683561190338,3723878398533908756920510714819,2614577723545570838075144278980,3644650234838872628229737812933,2674044787859293618926168249286,3624823851102008771389601289159,216680227991626147812073671582868935624,4912455596463784758257938600905,29856974740725743914825768683082698,3941850147122770305940413682635,3307908780684068547398021354444,3307889435804919377075756274637,3307908780684086572792720856014,4991683760158784831759117456335,4991683760158820860556136420304,3723878398533908756920509666257,3248480404358026903089242706898,3248480404358026903088705835987,2753282622960598425473797788628,2753243933792595895187973280725,3446574989898129970780940669910,3347527697054273456135469601751,4714380351965818014969986159576,5031297842006212819711761978329,4991675297235325671585865274330,4991683760158820886948710454235,215350837716757361802056450171237143516,4575714142308998702819847902173,4575714142308980677426222142430,4912437462133768681051288769503,4892646137688395506226247963616,4120135278462438794664872514529,4734189810446059357424277459938,4595523601084369933855959290851,3684259480983130226464554357732,3090043417567351111140193866725,2733473164185317266431576445926,3169281252668908119269104423911,3644650234838908665829293298664,3644650234838908665829292250089,3307908780684086572791647114218,3307908780684086572792722691051,3248480404358026903089244673004,3248461060364195340917863093229,3248480403177309174984658392046,3248480404357900795702069695471,4496476307207549783285583385584,28559851264043388645279596993844209,29856826167367962444069992995918834,28559851265248772635984480359683059,25962603507745050016945417319617524,3644649025913053013600563106805,40242687689799242252902669551703030,281815889647099266063709255949037605879,25962722379003041012127721604518904,29856964829951874714095794441851897,3307929330356966659838521578490,41216391921713714539212265485669371,34401264525766285732600836907078652,30506011848043778176238358955201533,29858083935000943687647064321692670,40891873368057206489992163032306687]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 974646599281913754760411698375434224006640952066186320908212868212746903696422754075472520950004270269402717017870514912045221710239495704009692564377065541467594574550531173877053338290471423187256821992105717889324814663951428809920095642157373763828952572545596850414649203668050119492020741776988908274238734108953735195661720533953177573056123379520795911788502160153848446431980771494608377427064559143295281851868930896374076403768007196017815896820267102414886068957157758277890007805278852913435205096455288015668735628692067673542612087449975084400987149492368247160014688596030365191062054589946331655737410414612589475441778598223014985681775557828398821669612773139932677819853649096101488469688443989200376633689089272581969638181211569159516897644602511364883036533378885960924892717064378953720073112290536370482914961798207364466436387735376947124303181311007690792878490613250745908966639638722882453666479340585873301519189834790593027277026325288931264019884863613052444469060652157084173382591512836482726783244389152037239290964005203848140868183509999759760284465102531966993413877522008759377281450216780156737254939829995586633693321045373513172092594115596628321506708695168836909343033395107794188664237354313079910568953184974446755026918608552513398095800700778282613903985830999586179346082151343534802471189124073414091201438981160918366343549479481351112350538511518526930470221163721805251627581579714156796546092404481097802638535030210451286833688241356809014086910617899696082337667824956303148952344030775341355548452864431547241649912356628790653361918958536405093537717844434670575914091987967943878836063025990910466416476503350341006181061577148176516610917390194061293363267839694793558824517549915118075320462919932757924947665154705900703632686000020304115284775644402461790955339151555221540671112546656345712680725548848280544927306587172004830584447271461744583155918098148619213974884920586213522818509318691749359320862951681786371997964915732678239740898532526991926086912137914469187641651378698712141527370078345544226775025216236015943802685288575997858142590477469496805152805502369280837458913531536970263146347815538506256743081231795999159700616016007167873396952339038736157938864552686045132141393734412826157476009871641715022868720983482987911048366166146819038367288638103995569626875936486427446169872726854386774370754553097856391739907157576108752462338758931607377977062226176883636590550198059339901261955837120224317796041792549531354521795342882390785156260471327093735262610686105597982103067203124863794122052992411817352264010101981412821670286278230336107944521262085749650744034339374254900638801678321569123996476203018615193336725876351676128089608042546173714072688398510112826943150933851385260594418425945185644249959575377533511822886630216600280781770813741229142964257564722480268333726382827263572733895465862311818244823586629830938271155784075758646106626776532246635119940007089241666956622111810975804701382136200230493834523700676380483733046494369304423761252646478638989687551129925058442334249130587800495501619254133074241540894245070759348370376833350415011481664196256626626342993984407549746938959085396945923275401644010281346884081023442459366472303194675663390774695932945453939510707991400898003783499443019155270020301830257941726312940794705376286953649113478340313392358372379580864722992498974486460661670603829180289573496055875692167855001174662751866434470066851754185040417181008945919406885211590632287709060672824997796806049052351609889565518665841988126406892478632739714589139470767651188277150457430533364854989399131157929097225305873234206677305635549806358172640245744409108263420972808075909143085194440569869322270236940303213782284779534528278799240838039559328807659739698757871135653359487327735747964342926768656124315031688326969797785739778736717465787217150480106845066889990742680468722622809270863939258507554024473153741169183441002065903678513041526931497723727229532159862717989859690674292317835152684145145995046954691751838018283112968842869510302796377671740802324987524315118787766515168883827986010213749)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [40891873368057206489992155247580160,30506001937269170889557269914817537,37731245293834006478215672414615804523139766606099217369399890000575935683406840911280024068853107888095190160388,181245115454917082018488752111769658049384592708614,3169357424292756897250105365511,30506011848043777960030395153749001,2341300877963929563555027906908830953804812,30506011845625926320801142173078542,285803330275256584802972368094839116816,666203901915185218680029437335069074297689987163167823870658014421693812507622967240810275992454749583346151691752470,265862395022569459069324686621476656152,265862395022569459364706811967606887449,29856974723800339718400574065513501,372203474579307724337596985681841820703,3479275619725248328983523385117586881175983137,212690516020836410021178806148493480995,1227449298895627424238899806893188134543410991115729486724265744352683291477752235981235663838137416782884,40242836246231324739699610249237542,2341268975356205881830385713793776831861799,1227449298895672241517177754451026438378853207847777065557696773730699718687927018209885271829809601811498,285799435537612702230394078295844394027,233962301564954217193286221088143971373,10544838510015920506478571170457858477467634376103020467250,10544838505996790911257796658915108377841251429427411424308,233962301564917945138872997732151694392,10544838505996790878585371873455051089480949450164382471225,1256565433097116160080590954286186997465041632364300003962869013147509508731324353809206511304064838505532,200727544564406592507241439458740343870,22068687921332918247471179847046207,265862475865002155865607695309296112704,265862475865002153651944363268621472834,233962301564917944991317059540984763460,281816538684205374434173162794622653511,37159860451945310204367207345001545,1238647475159693726396131416041639443240068468386422807683669100339799173761883066246159491357891981579339,233962301564951795799655930503409701967,2308629786381926529147720057935600102413392,281815159004974888111430989679873496145,40891804032533788688449568587387986,233962301564954213651331188558778078291,372204042546194121397460360335843202133,41964343434077515671583358318487119015909215471751606002810431728223851606,233962301564917945138891016524679582811,32453905642403350847595833979311196,4991680133381362016668612301921,4728248039213607473803321072649480717419746402,265862476172013705378482625205320029283,285800814810803691075644055784470811748,751327671079381300143742187551609514912241527158019173,29856974723799896564089489206973543,1481023850745019875295676635358312045745256,253903155390880393044860577660962051177,1644360053834124851057981014944960557257834,269408099156990343750078204944663368059641247310124139,3666789717468756055520180534594975302442822852179804280407148453794927,4575714142308980684023291909234,353595011675925481313622101479824364659,47489730822237565450709589855320293242477733425583309436134607643176473723,233962301564917944548577176378059789436,212690516020836418285482280756957942909,281816538773396295365715393560767108223,27098388734991847698855393933857922,5716005690453829319751669583890992020991286702870328944601574228399238,3248480403915305045320213468296,348928272010818129802198241841128772747,200727545010089187232423986059018802317,25962128096456232452716146101064846,341258444614200919313745958197302217302307576102360208,253903155380974455616898176337311634577,40891843652659379770786331343197331,40242806545342526317200218160272533,40891804034950016725963358953182358,40242806545342526317202417183528088,11330096293040006539402480719477573655202960538,88431287059663199562113333663126607758584455468187,2532101008824184596617549749376384165235901214588136662562066785683095188982609865716322566878824416419458677686518518941,291120890849837898483242083660603266206,156864157617870762744337563727712851103,99064255648,5358087406120805716087221327009,150108459007688294623279009633711629165964585741859444219744187041790947720016505875005423901657371811,99062617252,2814859607507293618933214021940750292456616,446096283949101959950210219,271182714529760371142984030935738750125,26611551472501694385977413647635631,11683460271360928952060639893886130,233962301535207383458027994200604153013,52093929536524157818041,1211811549838791280485598579979282868249312712128662598557940603957736260336355062636632263193156720366778,1211770538253560075869442108674818111902608722419607013264869231128233671307721134901588961438632696190140,19148843016445345784024781799429311,233962301257902770029004739477327877313,265862476172049973448723401007897777346,244588336937369965121498335071832544452,26449272401930184010181749831210181,236968727547448260767086522290024252662352056466834517009813837002,37484250253796350409202511431046349,233962301555014424824607943530302182608,289791500574969112473386983034631886034,446104400660633770826765523,343615741612568149783125404800753407189,159521477319078196647846131822777865432,289791500535351403996074101564446774490,1227448751448804705344801265602563127846159258196279627114340624541388885424457466745224787787319055848672,29856974740725743914823576639247586,16588297041731555581231911882717764111850055917771961346848272019143268885615060427353454435996904,180791640716103037802978328794078909674,26611551483382321910427464744834283,16588297033276210585309783344414928012652594068497513642786266724292676657480407377248593155036398,233962301564917944400877120798183134447,28559851264043978941085557385893106,362234832558000212017263669949102101748,2308629782487614741473922008970908514129144,3307889435804919377075757356282,25962128096455789640779783964759292,285803329829580036330057194135986017534,676054403464283839576824806371051605788864987368414981329480812650133506393881133198160821863040848640093484870636802,29856945013239396436858044321010947,29856905399158139304706844298581253,25962752096817538851017280993006855,212686865177196978851373818865549481224,200727545634048443732645679314963469578,29856964834787577434037588602557707,3644650234838908665820970751245,29856964829951874155576872342689039,25962752096817538850997489246410001,157129178440825475785569305188822543174088672089363,281811264772427466086040704641112741141,281815889647099266063709260354600310038,29856945013238510993142506262533399,10794834846150292915268020629002363708123714840,372203474579310141894088338353777874202,309094361428733469625918780118965491139704392175335341761544592180543799745451744249594609840704432559684213822035228,29856964829951874786206165037913379,305742967166545125882749791263095395621,16415090826825700055800632573809323406120719654,3723878398533908730527935534379,3644650234838872628229469377837,22068856289649154070303106226591025,383605470846563097709754645347400129687009879403138168919693033952287806199095,25962742186043669632272908510729528,353584951561122601090581810463697343802,25962752089563983933305310782461243,289792230989307687936742755783931467068,99640555960142467707425384228095964559872417039984628969248062,305741506674584039602324779197553579328,32453885800303577860326058170488132,127415732778807752233133630809650402416250280083694660167234675234139696527214628656440210147046954309,312388539069637331913081823360327554375,34401264526974473574346300805322056,29856974740725743986867969826723145,350936555684355638941192705867319153995,212690516020761456177496704188833764684,116932263533857540553524040141639520911905914099023,25962742176372263093350481607529808,22554663466326436531393935880426833,27098557110553226165562959485932882,4991680133381109777697224824149,29856974740725743986942745207379286,354245183993957794326849152608494523736,180789044280397931634582743388680099162,24502874167286566609022247913330012,372202663164052316589805480618274985310,29856964829951874786153388748281183,40242836246230733993472114470327648,25962742176372263093370273354126689,212690516020836410021178788556307436898,212690516010915964745421141548668556643,35537247862103076625400500556862821,22124680539817591831485038769703506774580434278,25962752079892577412450068075025767,25962752096817538760938691644265833,37321971167507476194809173950993771,271182714549567412066571908728794912109,27098557110553226147535359857694063,3049095516376232303599166139747339716334961,153389335094862812509837762974388061213994339888199262874382842951405877218815569759840693667191952755,84329853001461163046420503086336343534373861231956590493988624456463863802818305399983262211996294566578246227317,11280538133259982205459231384879482356524236259778277807478,212690516010925636152086164764332397943,3307908780684068547398826661241,84329853001456514671350566088581400502740761816750490837231268097002842087782311503224465539982363823497518617981,2308629782568744379888528690664498496017791,25962742176372263003291684005385600,244588337076025294150126596262206150017,311559842919026534357086390716272357947270902743304264140319686359506742432590631795484515589380840806948266441807234,281816538684202956582497904731738084739,305742966938749651101484358611524523398,265862476172014913714006429475520648584,227315350279731086245170045999448266122,354245183993957793293813470082250151308,233962301564917944991317048532981880207,2703702151933648721566110946704,281816538773396295365715393568820172179,14585809187100357383054498507878794146311936896744864711760140702733530945857607348867841451464086,1756049853818697761575923489126634169510965784135227828411915797661618691372334411208957466010,281815159470450015765156589337761289627,116206072773551609795505225113388498002990459563002677006854681222102103891670526379190173688492299677,25962752021862366931282220647486879,30506011840789780320504644432991648,29856964820279730161315023364265378,233962301555033768375591571344690517411,233962301555033768375573541551139198372,2308629783948037364619671061099467362276773,29856964820279139865504664390112678,9099646038306851679229573180312466541135533482,5002634209217168460701971743419709755276561621007481443762,29856964829951874587979611712689588,291120890849837898483404235236615853493,271180037271499730046202059476307809718,2308629782568754283408842757536114598483383,29857420400348812579478538015905208,233962301555048275485498989095393695161,233962301564954213651187057966533350842,40891873363218994166107038874834363,281815159004980933183323050765439997372,40891804034951640327678826399929789,233962301564951795799655915099240568254,180786691055409991231495137509729637824,154206999769849879935613096073354286529,271179956122054274515806374113321948611,269412849394183482057630422354510742272736904391792069,233962301555033768375663628940072195526,28559851261621995177147189905331656,26286993318060046896767398479762889,37731245291593440916196378970791334038314087183232776776596598333624070889931229142692360328920461494147029767626,383594648503903658272815118164315391265035601357090403084041452173039719978445,29856945022911246021895213595137486,180786691055409991231495137509729637839,30506011848043778176238367545791953,253903155390880393487528398838243988947,233962301564954213651349200745378911700,233962301564954213651349202946281674197,40242836246230734389795478748698070,252563623901301424001135972225541379543,28559851264043978941089957041673688,2079974648880942740413629626335090896770521,904040344814216246511890287541567807235314452946589146,281811264752620426047860531181550573021,5689293989037653373820777893036176010788134487993077995005,281815158975264327168581900466495165950,10348656575402400095373021688968650468311176703]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 19887708147602385084099198069295172125658170212573450155623063128209802259859785255772988214818221126747374913255167376571010927027965453143390592802192316935247906286748875931471978062075290075626797981978772557290314791548952333358733040328375499373694210657706775608900814583154562669635343788640742156851963671386575116215570352062344963568608594288664263744959717481895665222132454859717399008474760287376454023501880057178008002486501983801408833722172112554536486293722224544370853531467631441429703409402049289810655355890637300138739003449614692890921779693240328768914343449532405164264605489071362303745942765301626051489568696089813578651746388877360321900564058281516904241906168403265314709751373685797154339696804585313396091706129080346577196193577730161706868962737586682379782204433370572334785926286086379394457955280183604580364502589448125703027727884757149598648838787673863770379974654915346247225351734921372806988870969306731098618997665105013021278834723727061965132697475777428463216191123902449550687354401967180013676079762153366318338547641400060718589918814886182894287438292212669705968078660602461582313137765229040296231119577535793832425642531814684716137607415540079706616467066889467571180818861988071113899039093477184974664605818363710943277941038366829714253332199038614927374912642575156721389978505536605901437400384648928646278384119421914057821510704308992551831564945029147861817830515299804747009457721752945340919372151356732895533839965315172351507313546780545987118406384591856802882928470141528642116253742287242919967383191896570683755162639655274804290433551871824747573881142535019321949951171217875893529244557228623572810780662346893497864958345369335135235961722359837404039516267126803256227845769966725767639968277362550450340923692633910333952073284396116298990408210327142583025364633712622781497264530667955540416389796733950771806347934479315804456015609307756650403776265047780842628683048689465332732313295967394327145164147846303000577794144674999416737262821242561409896155012433109726277055706357158456110499118436800712143101599444135978911499842302630675048874542635954055741549936437451463335725280699628384910867096729799138323439770255901821043274622966201993211838791039506553950723492502000889994807076632931675995233870557889813064369269686817470476517020601101236630879643092593751536299920971726918912041742942322704580418926260065224579832124903974740976801356386652698655209576571280756563577285822969054935512216382232017279966943912542870984152040572612021136304465932667563577260919233952565477255838754508568779878440290992023455299303487829997893872648680843789056687353534014641663844979401909656423042424299791805916088681912582574432471025217181145236144368756860097347303112726245973972764380328120702385076862673266017491404733204109037704198798743582764617053187958695629455301989695150189412454572908399631851571937164460748399955987293056658895167925718439695067284568592246877004745612170100596768202724818440267315746981847222996093436198245434014900112890634049756109289405110905621274121480353542585248551910009843916475024325352245694939563852206025385945749346266765946428929662077182616694597859586605287442426913232712232044640959356710380520091148711153239926283586918911119053614705066487143787620485637644107810425418267874182003732165244100642435305322731865005218847516510593625722892387950965914432120959367496795590495673866640564869791690499854383886105516921003394812781875458188913351567972098698286665660686373628260528279152503568082391944701825168986795848329976714380486604003446677566082032123889789934480716218923911224004101397907898220918842037645773007169724039833659662862049980363732106307565009488012654172716581881566243400335434719422992243289236942814275640393332369062994748204691362804420932985359841620134853786698808955668202392733192422031719858216432025464357326)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974723800044570442618959861392,3169272790188170816862733473426,289792230989302851790598324310127548051,271179956122054274515680266722927712012,212690516020814649356425727430185981709,10544838505994917615988695301111162089145938901406823225105,1287211729547928504647561370817046115738516938911127315,281811021314183953288591506789509633812,34401264523347253393620483181909782,281815158975264327168581929058360891166,3644646608061341673967591003935,25962722379007763540757770020624161,351586728002387961548005855961689462563,281815889647099267244372945263656179492,2308629783948027463517798767140080752793382,16415090826825781324099216635502869290706048939,30830530399281401352353118770599862,30994037522090575153807239197202360,271182714549567412066698020513477564346,265862394705648344612942549387177367486,2943916169519694873247561717574021342166095817,309095864624440290255015109626097094126992086434812289726375437607163792397888904444774220907837468125893308035733450,29856964820279139541230102888585163,27098557110554702031189645816436702,281811183622980802515359192178484320226,265862475835275876673440246468148991973,33103021987555305858152680596969462,124842218370755214842427296589990290336084395459797651114723400485134704096624871399856125,244591987919657471765212120125478967294,29856905399157844589160423312857087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 65578472720842807584040884642406928483986448538690821777291889374052946972978257804677987861038789368052372252863447476162306233806626453944415572993234993949639980268707964805996542753086465592262420571417491336012433028230509747508196119774469221717595650866672537635853231818562302623631172843769583681445283999218097302208911105219310203498135313310611323807032721004670662317450720882680606631754704148954082136025734562216622016558108945895930859624590136236429584933535161463977943015784660345126358327744594593007867248869514432340492029504567346080548056176286342850106861231386761324653343808248615042582079430227418784235943851991242797094966555072549786118451936665674382062621298081415387154004667612322782126205725278128847720203061673374305530604054144057965938177227655122323511276002832000015391518468161092507041381031375547510095109840498378616280799356016281036198116786553022301413159047774000850585880864405152777215798877313702391968485700169103120438452413704248529720333862996135497950040006236500869922570881899682035016883778161594614185755551639419702706192968407439774282110167701058974247464628364062442221493612747549973234636919465023142767808495680822073999540622938148948002003526179489473697656443290492982555688091990744435665847010191261740236876406389365662147167942402481863348211360232270405991354448737301647051445789644606303256390420919407929517465460445590043310095760572255261745776166548350299204973512697725940594797031020651389291109225024520047679998250651068097421559629158591139214599996372318430994047737115266228189686764636617390930904140433173982981045772037271795013150520108059435216234556377933705041078977423773769578223632265276977291502453165899789642896683977943622612170305007880466457114327961397500119140561118064001751752602497234420149409556389855728042576149785337321514874310959098280335324646536906232015933059201088735701895387434089745976723543079110721325104577954740635621608307745905739987125320879183256868763796233167177776226250117312867887682879777455769645291627468991279179178741030688364685013696658184156011932272908462515514285237485242616903105459772338174637850070444191080765220192827557337169461936876406784735838054444534370949616531212120423140651883622881209121123761623731512201408367174655377400598001160325740186793351030782361337253073012229523612212511186263282960917979690493323800830901685456518857452599003565744244759415561652925235787486680511468610279713949170328176903924390746676376647471617529775663248832483289758765943608282893428686389748562585436156866932006692271460244317706755119330656274185562740381512414276997744094070184400367555031810845763568070649568340912125677048137410220343153805781795938668201840915330387663622536283058607846290929839157031119955871485781975685746850512811657383653870330879572565885440819487782689233178507348851587442814462651418102092275373110464048333143880210700685768886904124555611938127902319597557)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169280052597579674625787074565,40242806545342526317200217354835974,212690516010925636151978058582066206727,28559851227771334232054041977853960,2341300879343272075559443289259857728182281,10544838510016188251533900306310942291436749129148376815631,25962762000337853134059480454010896,35537218121317955232211248051066898,3248491284690277327364642052117,218001829662727834746766376423557011478,200727545178482882498184913062997465111,29856974740725743986883362989512728,233962301564954213651421278147269629977,271182714549567408672370972777689913378,8440641630895969515191050947081083264323490584238689295743189240661204911505358280728008559499572903015454755,4536115777825355249546074101796,54455112777958980425765,2024938602694849924963358319996672086769792538634894250740456277342914496260315439843409762342,27422946905149826026989546490665000,19148456740462739592814643741038634,1426203646406363384273394833451,21905774882800077508576728058009645,32291636405231357677767748917237806,23853123972658047144816119916894255,36835133924361464179374987161999408,36835133924360283479665662222243889,36672854840491326993900825301063730,3644650234838854561045811730485,25963197755239945819331059543709750,3644646608061449760358647896119,3644649027684030448490648082489,3169280050826692261144004302906,5159836853209985630387390552123,3644649025913052998207131883580,3723877189608053087104158898237,3723874771756197649870732564542,3723877189607836879129082042431,32453915507237153225034192329906240,5239102497590665219607001962561,5268813058533514346204580943938,5546268806876909395149768038467,5437272044353652465894066198596,5546266388730122256313482352710,5427395123654208079483262867528,5397655544949697129464526444617,5516497788721093635854842370122,5467011623058127387116320528460,5120233650661538181613068163149,5199490834480320189646515673166,5358043881839388128300522248271,5516500206867916803487610148944,5397684562711358952885683886161,5159816296010221388152397011026,5278658539781617894542712936531,24502874092334789106400322591856724,28559851261621995051026607250610261,3248480405686318590380841637974,29856905399158139304706844298483799,28559851265248772509870494774728792,34400779244806634040597222914267226,2693952182761000181303219722333,29856974740725743968868964479965278,29856974740725743986867969558222944,28559851264042208053658877703493729,281816538684263403906550347521252923490,29856905399157844589160423312758883,281816538684205374286563181407927277668,29856964820279730161315023095765093,11683341414609014684498372260436070,2003795266946496588842850655980383863052391,265862476172011286936547585587996530792,2003795266946496588841817638312256127670377,309094361428733471266790740890671895170398097483903401191658543174203763389274475888383925922164518377739401216235626,10293784032579950653317198913237990764468031180402292225665811939399032575596825212258114323767750672116717676,12163153803728328577566575223156245673369756920245986269293,81323718495506008139652030924691049107699888154147841402725935654903116172966515613794615654766142903272574392432,1287211731689061386545984753071077159515751818330380401,41657524977319448158416254658033963592196535982194,32886730854124797821054468377034102546341315057779,10293784027931575583380201158294959131368615974302635468309452478377317539602928453461442309837007591389108341,32887310717063413337113088666322112093838343510134,1287211731688832716795413882423629771671471279035390071,5659067616262818260019198916439950213143103239413013048178100123930066694061322607793969782092672780693557600447348447352,447606166683197760683615782468577704922341420401486074406953392250,1780494285534711594611144837387546707443583404859219063419549483053871266969494451683158235259,1731605422102683928540702140865721631578348163411236593404282112269366115775174370734756698236,330041766593454182076881021,27422946905149825990960749471701118,26773830569670458128924066040617087,43893452080509369971880380652951680,44461359499843887198057044671305857,45110396607160740651623356712458370,3169280052007283877461758482563,10794834846150292915268020629002363706244438149,4728297049179121278206568344148675895746467974,82526172297886210885842871870859169026426595287538822855531696999057070155982287538288614622024646700376340404359,8440637147305390050614482898964299558440420257706514661144622096008602903010127933546966622573632832846010505,135576197258,37159692092102476203906832300873867,82528319012590777459266312718605192419092823204018762687659887015481273353637213958628383079304855556867540228236,1053717844979177208324426795761812552790788022872184973,128627666623434717813040380341575231875032212707470,2079974648880823863103187320888480700274831,25962752096817538832985289760184465,21905774932368840270103697900542098,9266296647968023546178553397199624181891754859155245524875012678331976091115287259446073998043671283812636819,29856964820279139541230102888487060,388070205934956382462777500,25962128096456084878763556424652957,28559851264042208053654481267595424,27098557094836009810795287969994915,18912295178802991661124481983361026038852491428,30506011840789337598651277476894891,8444846458827740896203191296440059738338733675396953736997677866873280327604860845687181888559276,41945746405877330293529838218582189,63583038065827956744964787890786264568128191338676,281815159450642974103518793608595773621,84332000103642116662403146214180593331227036007507508513045806235209458724030640322447888303651006337378416695478,244591987919674398055284646012853328066,244591987919674398055284643804702349507,1481023850745346749501718801246537436633298,30506011848043777960028198278011092,3723878398533908756912188168406,30506011845625926572969730588186840,8378019454101313327226415553751859894960020519312752668715312134567989379861494085966059544877293,289786876145961771415217476801295685871,1644360053834293267727412465343777556863223,244591987919657471765518364900140161272,9991675835614252638611677436961386096025934077,244591987919657472651088220817162934526,36835133924360283479665671080614143,1022707452893226700990920439809594856513182043793448460594830538736339079135008415208676890881,40891873368057206489985558176897282,40242806545342526425350395924060421,8378019454101313356860144141533140595626726162415189097307121373646212156061681477177004343269638,218001829662727834747757170540064905479,65887010150625506511631089732596156705984235308453672570165514,271179956122054274810954279288916678927,187094868518552987273911242206696292330625631656208,8378056123235685766395765328274845361979094756124307749256132597450983742312412117661773314758930,8444846458827740896203191959007709030232857269133516515592121302179741655961970141289507373291795,8378019454101313416160167842193697177324800470774646249065753790350476223352275720434120904513812,8444846458827740896203187983467006961103726156528150735400689169059024128979844480276393766263061,1022711929409497743250092367899889135238073905764692425446072249984749174411346985743588366614,1030865046547199785461587704476008116090680783900864143925791216421935631205370457902077286679,8378056123235685766395762677869441876236427256124769422895115932903857112296497505712903808981272,8378019454101313416156550885531019045068491813064427010623811973660034278732100914738460448889113,8378019454101313401333354874327862257192036029048176835439490028254102776225522932577781697059099,8378031678803969752560920413820485189291586446038447823731288663384216637018958902469625148184860,16840188864677635329558624044360375426736553805708168176614046739550178973883072426825832569117,15797099130045857548008788074039248222143136271376604695272678070702651099573008824715796650270,1022707452893226700990920439809594856415078383935205544146484479826420067802415068590142232863,1022707452893226700990920439812886267558494949856161058320336744512194756920222628273084012832,8440637147305390050614482898964316747432999780246563284079619481993200594725200786054202468915291603507190050,1022709939812987857612120014330209299384417006698905339616249884944950336895525621725881538851,8378019455096142036405994411014905369668105993629886253245047151218214551039552635049652349147428,8378019455096142036420469968295557893348513913112436842807920289444869153133922110059833364420901,135617922992672959239844252624612515925940521837697201511523554793683563779979825946114544891016091942,7339757812997187428030669075481818136720243593364243992391575792469218833377417459728440624233031251534125351,1110982025155976882092804117522537851571106463657721398677959795222670617672799540479449115245806398576936,1030351214437551483594221792809305311736275626022619918910916057443804971991974272571413978806292171561257,8440637147305390050614482474005496573054765516614271166434858653966704552069680512220237838529979214867831082,4640472812496279253401050309390795487197462901159204850062015606509052931767137252808817952459517277516480252555454159147,7339757810536363476431928986451508136533893448650659533800865854561268913378991283078601046205076322331498796,75896528933121025910101474179364846332668262765428009676910611098742464216769891507473614506231114937359505709,9255754025429164826579397210513784767694707928340781313154147495017616503649112634431208234842759421335854,75823119058357513838525247375230380893233677169788629763649546734663025876307115473994774090781635036475136303,75749610634823877452476560417953927481784525332800436691532669493418890008311280847557734893607865652030314800,7339757810536363476431928986451508136533893448650659533785898616114826491290159301510379782570870568088869169,895966529606489682181631956353943864322976812193771394190523148931556550255477065376979414595550895511858,68632868887559556477206500908937184474173361403086059237674072781407940873923632524948496425511131443,40888035145830647795961954507651702471961521545652491535196760223907700483118171425680440561215099195580422920500,8440641630895969515191051311338921201241548450005449581310098669565909207307020982340318073685481750083508533,153115928754265930848111576366655772990987455237412803006481609648006432766198859418827095695236897078,7339757810536363476419992803804028075272679313964637667832580605234488234885988926062045136045401767277599031,8440637147031983710016606408417758492171782942241300838459569829311379787282732662738813269824227765485934904,8440637147305390050614482898956900625967628544542794261149141173644910693676068588054237833964534792282282297,1110983392521440068053757057627169552347582783564254597364321552251028691958341998530424795902866964453690,8477333125708043875996009135791667147159240191239701786624804440787039137751165366730096732074953746187131195,566472684159237489709171447445480481691166849284658988125944694404317619891806717724521246860654621845690542266095932,60127295983913889598930362257071463057367709164812436085632062585560061924945566097607016811207359152939606317373,1113221769898130239384846934843290722995407473749857180395547775705218412293760823232688394779412844878142,38483127561230406174446409181855408150058041751434516643778577148774858199335295438458941736870254083284721047871,60127296004072959410427241066529209035575425811364265521115741068285470364037903300797563539746750518456293103936,281815159004974887521045105129060309314,180786691213895330036846605238414874948,1481004571746467187767210688394810408147269,281811021304280432974074240026029594969,1110982025155952435174289670428418377404447389468049113925894514709171330502205310042827285811693701142887,30506011848043777960030401059264874,289792230989302851790598335305243826539,9809162813379557668365207738423880430771185112591521814892,30830500683885788332508126117271919,350924061353539424318362089001740212598,3169272794910591327533938547073,271179956122054274811332581657615800712,329668097554835392978500526735466338697,2814859607345034342104000622520375800076682,850780496270947030184113091622970377538553910440664842034571483532,1110983392521440068053757057605457762579548651548044959210583335323015679345778198581146894842965256149390,29856974723800044570458016686971279,29856964829951874786137994779203986,271177440786321753299694849295800605077,233962301564954213651421284744609405334,26773998929515800940641452321511842,271180036964486970131641859677476362659,281815158925743098229357954644571330987,44708025659278123943421507546440667954605955358223877668313262839502485674196642985626354952248127027841064508734726608099756,291121134486348403715443065359309674937,27988434022646649580479118681418848919481708205668480785073438933113788216048913324531,33103358707245695955364507380619764,25962742118342052648240021454494198,3169280052597579674625787304440,2221527468443190093151927993172546982517241,38032207365178486943548614007404797748977960905765906913183074539757235304472147242142546210105596143901413054970,3644646608061215570974169537020,562240461926887886661275707332630631926607069761951772444123285423470025119044434289479547633112323299837,562240461926887886662004252631377547457620910628268835370270803643788689045490455094843895778706058222078,562240461926887886662004208167215280328201867977010592034114187988114577439513863943131636740064276486655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 58491307707764385127747542847815851871839913651966588057461278760045893353848322815094313099606619184894607394729442209561879271318441404135024636937031257245604362556297284324503752886994939066440644649548694589224819530372183204593251563085621756609951410728121188713772053556987774985243773665561432396022997996236304388933875310278212229670695444678534553249657090641961104993122056641815283407420134987265072904321733015531886317352706487607735370960384558411182770107212873109886888651728052497877222680189503992659710925396093624496753046078265750413639468289442807702729487064951737669074204743908485029393275580701153837214749033466188062298188344121521298903979951615993159894803139783367825013217675234298354315796055908455049600561763336227015458008254139012391956872444392566914274511124981324253661859529982689485563733815317639582536878646888711727746987336831821365601939212467538364463124753963303661337624211191283425363694475584919185239963153577380263830264720271324639335208361105841101370520740848255336336291339553010596144671373475167361089828129502790157179101027998345741558299684600993580990500316078170620274069740668036239155120334245313270607517795637299836402670742103873577405681981839090645526687411643592987358634656300676725576764804513777557826628318141392247012323792520552610824893188179880774466930988945625073132522795519018380474142493829169132901669442020136855081007895951548077280810372800882742016058280572575316915651588032502779403066982274433317553549136930906145913369200226739799727926314502680304494954129705714115472214856306359952536298983249952394188343442832307420468048315161738061183536013086492174021387981269612996644898053794561675884070087511394317111724957755732265391044040433691934191819602224375058584218984764229756729798372365359874185317338327317755300793524924731140908418698486931044349379954189281992630003038834935759897320074951360361828920098233445770519899811759921504473485689229452234217210952081409397199691583460615342000803779589221858111451640963571945306108597282073732617192614089088887687120843055893464592265304615131704328450903742949116846766934060622567716261428703119483849858149302302736570749247615284176798028822473505190853963824645152295905400516372343748965698616408288308704581240036599487644837744344120174429038073725244833864405900156380300560751281945410743547303980377685891020971825671941631481602003529566279076177421969675173397768647001023380566305821708122876410819670248861923940155770391739934876632733825307870156272410094838664019913330880315390742334930128298630541234402828486862895669130063188399829993151773996722685455242548957544242605999430471676603967437035874004515328992230455081360057253515184956547221578379045476982988861034790665891449912943630236993854311345456446443148090220218441544711246445481022459526034906475861826286270607763092807864851591886103413203114825132865846901654647192940841397198469593089815489999013346568804120467291586804392338857408597142312899786985907569328251272319317294331404402506809550210259330818804838789306491490954139978897851361847686173922837575288605604383102799091447236256258620068519369653259468479913224589302128541856348062838939009113612103207681421807882774632399378473310432561806525029192898067830757600711481768703499386791097888697453045032456225767456476732841940625756422260132446218136937909101836549998190477346486659245710625359196417599410998226804442308880687442075424942266840295400715876031635289626717282903299576330106868252796998969591328765563356015551230280272015353472511138464278844259872099367536089328585052704051550834657107480061282001744966476117298367627533631946533025628780106136426199046485650311267554817760926116686450214207976930429124833229444974043441804878541716692728051010315802028039632699391718533555391146607965551746727569250957054258684667965525318575177945075434)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [562240461926887886662004252636805301640620107288748725292553049324410719576692356534193470029076986173952,68633035761546737798343747820943800318697294681132856921071000460711249100237696210331901352898304513,562240461926887886661579293816630923406356474996631080531725022828368064056418522569563084716688346814978,492562808865381363070547197883525511272804669193850444424575225076735955625731208673958284269611655091740416923507204,566724052506352463230416627241259110189289866175045955771740622033023301396888642649798240219223562492421,562240188520547288785513706078550040423782102026303105242900367503603277108569041144994378965238964918790,562240461926887886662004245220683836269384403519725794814244701034509670444494356569558519272265761266183,68845086066851032660246005916033243145597271718192274187976718285369426534315185441169446683959509095264905435656,566724052506352463230052369403322192131424099414760388862311717328727499734187030340284054310376494438921,40080557174451183692190109838809610,2373971310124390039708249346681830655826452,40288013329350044785175,281815158995071367797147947480680503834,116206239724948645015845484510115515574177102254087986424358400772479844511755609185167490601860569630,30506011848043778176170189234281005,116206072773551609795683084477438440525658353919827822359737343516050481529522731192836840520132172335,369545748764389562217864992091783895600,190364379786527528689797573576860951731489330010673,2461073627982274156413220053290375308220978,252563623901301424001135972223662070323,23853926181988661291393373482097208,562240461926887886661214858105760128047969415472763262381119982750240797664372775791334630826784755653177,904032306555553959090758058844574930838964656335493690,18824324433768419273541641257097787,281815158925745516080961155106438650428,446104105512724192085252669,850780496270947030184693009000118460968403774504092543313112046150,27098557114181036642074975015213639,149835119494095144560412571368659704851927117864647459040000734508368789678333659774503140888127052360,22068687843956943137421666868927057,10293784027931575583380201158294959131368615979240555260146554051593029105574477858085043998945318766660131410,1254325688922330285134908460705949968226246138951345364246531670937091399776212498535540237567064178530901,204715715834702797636837746145348459094,5486560503535783591158812091441884316251036247,3179183572912907672899575454300,26043871829302538359198280382487134,47371563053654512605791,350926495292236060458169623517155629666,8386803419079783444620258385765274762246756974104647146083,253903155390880393044392170315171994214,212696925777254228999785128522730084972,89890825980938897882577792926749163330785217092206,348932491296809660466281005539713423984,167497332071614554076065851949775329907,348932653486757012514218377358037031541,44542132607899221315465899057322614,1256565433097116160080590954286186997532453017966008522383983161262033249725963378181775970844635098618487,37731245291593441183247721396229052922135476918407212653010161343757099749590953948425858434959743816265631898233,281815158995067740428888890052562918010,154930414395905553172893148094145115970670670649979,244591987919657472650655767493279586940,164843095365997562055793276340720114304,200727545178449033017939542416699202177,16415090826825213277970147000060749493430131332,37731373747675826991519036806855598769916243896525735220400429458696825376234826223895439401473017309333198838405,960902258222614629489396856794640301671396597836126857,115709614730,116927892587787329545843521772612853030165166889619,7358105799464284048518350412308287847149012788167235629925340225463693589112586102816651278139066368531733141,1287211732179677796200997457330072331385400454232152726,11403624619292055439145493587239558681673540784086392279270801771494813948067103613736073317847271342619466715607980618111493586819324570,10220392072219893295009649475394885843377853209252390934808760559070546263095820999891985103877057522532719260,30830500683886526202271074499336865,253903155390880393044806541060623800995,5085179765047258916011428637939731476847336101,5538024655332063811801504745303006281617283008075068942257228127425186081948658847984529767706225328847710794422914489000,1137860329494364054172501494795988435167008284003982426883589922646623074681230146427336615197597436582571,2703807340139288344171867839150,3307929332865723853856846682799,35038518644114865269169313283548048087050097322435393910070850848813552798239528967669344292132793168662018827462645488130738,233962301564946960096413498573700242100,28559851264043388645290593989171893,44461359549411616743750903688960695,4496472679249391230081975818937,34400759436557670040780546606635707,135891329333267851487408073100987637084400326385438707204627664964338757169048377700019028662971112124,135618089907402352057343390820978690337131478857537679866792323962184305269914208032415287158723680957,2009142084206316353665429595411869469874878,135617922992669974996861532034719026727238685219904529686223747670407106139578687935978394908721519295,3723874771756449818464516479680,1219686991570862150468904830243320515009217,7339757812997187428030669075481818136720243593364244139526114954040991657867564047726343515266192735402564290,29856974723800044570442618154556099,16458891953818143886143477998843836195359791812,34888131550802225155689387042216645,10073608160796662229692442964325319495409814085264159484059012140760772431493753556156633330523676332827712198,690804152375832307131249867729486110002820219654908819357678237778443831727925732018285484927706675496005366804749000,19447649219720408586854400377487467920718469834,1101580559825538052688241634982946502166177450197293772,11449101947614859740128752289847120009569101956827040149114096055087596113277885792431020067522520669123636138082178701282419402805975758,1666420270859980373780111878836621530424701174813926633383925617890025914182747596136887982799,573443287033279424640503345226295651968090908916306642484650402372944571339342035395896918900955529976528,1229688496190982509553901654339106407431377305951699612244696593351636402882553752346406913397329626241745,4418377245451454102566310932709433808124284635238944414474519403446902454421547770560332369119056447653810337140982258386,68632735367997959444431239680168000911422915233320419730880181364306226374507393762969748248237021908,28559851264043388645262002928753366,1819055462683141576344288405782043337987247121373699259574605935923072744500672881463246907285886581175687163169876698904754691087068,7847191370705805084412167605471063278983154255849974930141,348930787247542048227791371861170952928,426761587546799704031468258,290175255597014604755016419,271179956122053063819099328404272192229,271844407573464186166708255270979115751,167497575985475619003102206428257196782,10073995641831812835977959593536033894851179604045888063875873111293915099651069412520111640627920222050949872,2024938602694849924963358360443176917915678310222178020081946511343304396666670540634357603061,696978715322273208258412663338382350359286,1023782637246374174374468139226923248000974142375566073,249905167909731594173447424219434097402,271180037271498519054347108591663323899,282480259840127418054408643319870987007,200727545178449032575235703445299698432,1263269723478252736305736093455941511682818,30506011848043777960050192268565251,2911754666534079754208972741380,13470597561010530459162751004985725625084091141,159526183283815438914518523382678690567,3179240392720226253803887205132,27601618802927705554072284713539319903411683119323551099970431786046123016399342837988087798942350854615789197116477695695631,233962301564917944548541147568424262416,233962301564917944991317063940373486354,103856217867581424522463737713902342651320371877544287969549076,271177440786321753299694869087009905429,562240461926887886661275566508642182081435648657351497346952557871403708607918740409164626460726324730647,2373971972953575502335317045123607565048600,135891329296598717114857745157447090279650050437483152084219620905363855542860924009520898215986174745,5358005193851833090349623122714,4605864903758964861876278742960554684772393805081929075026277923368880063194110509424693105892035803874433821,82372746416715879092079915665150630293524808973276269106447961261924342693841360641824463443662313313031692589854,10348765465759652496771074175755798256985316127,27098557114181479363932744042617633,1916619174420104935158142454934804745952034,41945280904157293627733153740462884,271180037271498519054347108594079243045,3228691499240032483407235750696,30506011845625926320794541882088233,289791501119667565757524818067067640619,148888465094892210810188331483708136236,1219694306057356990957063261885500487244590,11196291815866810011968004041531986138970037039,81921771152055061953769186626810369648504577061089246712534584879994066034056342892086559844829036361358931761968,1916619181235460047991614061899525712255793,40242836260739172444785331632642870,20528264775956268793960564671322935,50423370432607184664906888867215165741434387684987820353952583,100625282376975095561206984605380154038160022135702378663412333305561722771407180440798002158520867669,2015865205591647052364411136091317628068429446899275917414993097274631425255119705,4660951427059959950858553876674384764976819096551309437270974906210722827267327838342118442982117266165963750,46359081933359577890765363013854208740671994127264464647541777842705518337891379855382804441953214216240087545669506824248312,425749259310099787544941323261437714800435533282774310570758465061435494318966996645722672116671576089042651985037960630370755981718032444580889729366596607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12926267931760279968141257306079221850333443255622008984459837942190225023239138388585766150388878930260590524949888379996898736007526947589670211073120535430917840483256442289139105097469412170410763635597640867392278714966005414713649334695054949409381619403593338332693118443966960303466589058616399973443927993324462153014745716192397393619059691374051885529132444713352388013333156517932238301526274276324548347086051698318051546712107582191526751799257581059143722344051057113748619844305780857226574709395755984521404664139425727195710481071128640533303942008587016638462415964953948279811779831010611471169064442164937606153489002521141839885925388622519688053197255668900258543875779276167717362039735793518813920050546043352099556096788750028694611537699656595979191221197508360350068961449171690696602194304678505701214809509686225429056951471399070317432919744109876289163664111691075599104012226824672685960376919129632627856653062308483005060810433041265305823220502967365078778093511189644606596804494068406182074617995737759394304371557272462154178726988041493307345583268765491649878264542757949785570629928122297299309920558460250092772035048560991705779450192118245396827326681745579399190378118351175138165467635555587129375594142410097519136294480875933607268429546113355141978416604352287185744226488765326565161353986570733679108137075611608710417174199744560546716540628640962429035674652697739273890703259110101747211414546145950112717216604433157474141984851194801006737792230555349919412715791315688183702117274534406730163325154954686386584095143155725432660313198911558917608431042167773248037109711982363514352728873470841669179189945170470936927469335599617011631388201331671390292014598104393666900723156863970773326610859717288260508644910252846002907984399939692390254545854918742088987546219125269709752465695141083770895919841554772966147600352536408191549258313723259385409706930821426619491830689319371026932063899498958966335211302556405956247467823369421860078401665483777903283986002373251764186576223477660460713938405950919812803556897205450554811910783979532934532417880324206292508165082990402348128169248593032976686084224946386490258372403514476273167735884949854495335213131244302506994988402410814307662088099756908927609621264578125510633600609885005312711988027200025890275854206294782971208734762829621104725588841104539572594664056625735363806097650059021577826131362603530906812943060676413869575517516535119371313747581688225426095567959709604120885074197873136152063150709354461783239962407716248116646468336155292942404592442300360996312306582062166367599544403712993636197451186137409053454683037917830412679271547652484729346231718751082497427414766684045695597910641603180419580667328762742148317536489563493724533625820847159453054231525691533046139352526648470049879134374164822131339909434309854373977654382976035362004565181479133344045380211636416861260347694064035051993245148847140882593721431139200440675878516638916758694659122766140173340133273294507701957070107236081449241603044146351434052495812783050889933230469967523776174912364606134458985768170360894950259843799583324121724949834849366284410280616222437010010064808655722413224955000456724073180483089600390578859114823465765038815876831842569697563829855696846121856398755418025989688727103403243211728003240427858638763422090379574929721727797536660206830962485110250677885874541105668115549799818390105032626146280789011560139418889483418284835341864922408074)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2532121943394889262302038056139572705115734394244145205781074087812227445046729391411059868179866302753802414743823162375,25962742118342347886217193354468430,212690516020836410021160787351937489999,447606166437992490392351740450328299844841674001001433064397708428,69453588531314729911961464236294996216547773727049074132307870193209537154838841230616440599436434573,212686783750385253642010752775200611472,3169243775968500065764688534674,289791906777763158809924318839562706068,1860301257297869585626045318705018365687039785767863149329015351743303995996871889,317310643624962961497778481462557057410980758411123922,233962301564954213651403263748224851155,233962301555014424234150003593870056660,562240461926887886662004252631377547457620910628268850336047569912234571451223142109582017055455298297045,2177945404801116462586411520497713007828183,3723877189607836898926196858072,25962742157029450015573799938825433,27098388731364037204315770187914458,356243407552692432836389369606797597916,10055260171868608146185607949910940827350302186150453989440114352902652558798178736326208599671687517573324002,200728275761249002707384825279825779940,8190643958062047284141995540730335477333029005323231403239,233962301564917944548541147577282632936,25962752060549764190503218990456042,290370052970161854091564477485846026588871671232437484,3248480404210452950499029425390,7405826668990339655455143555888901741899178205972399234288,18198753021486613243103014775739945135396101361,281815158975264327168581900465689861362,233962301555014424086594065402703125747,37731428787163121369016323558535718620752232506656056539692075113255009574613032095087266353555672190365106019572,1712159033125288988024069412778020571260256665524468418475123384884471,2341300876746955265890076960502016124558588,244591987919674398055284643812219460865,68906775850118976930868337774447993209686580575561539741196124350359663436190082285009504127380725036,21371373725824522494926580266962631133649178872356023410763487682337571782849751784751,29856905399153564386058177745427761,1372167390997605501466184631952828272123191,244591987771101040273813874835413441871,33103358709663842742498945082858832,4624255449204118806672780681611493051381780218470401094098579202295442328598171146143582391233824297888882005,25962742157029449979516414812233046,27098557082746899278730761104465239,85175122085617723784204870471532909046140630392380675476168026,19179936787628131849945288577248212249136766299,29856964820279729855037263354240348,6645280840870082552830561958832198327430190067475116531039,11240931419214543050377778482216664993595923808,11240931419214543050377778482216664993595923810,11240838829844005601466082011698819913825394019,3397363057302449889772368954400847485807153653264441786301025153719666,414717170228008997206892811379254995795962400867915080341170429318,25963197756447100751516811624717764,281811183622982011441178835392545430981,1484751216127785373920747068845963134423286490103029192,29856964820279729837040461594140107,227993396227017413817590097030895822259691355623707358443134004941667581402572,244591987919674398055266631612733234638,289786876145964189709578563828674338255,19263488862230407419927499096389137236172722570956451915587948517395274042669389126650600385315299867232913582021143157612718420467490265,1372141470727258273631064972426977597627867,25962603507745049944881226211433956,8411471661391476676131388888482421046104662208890098562148362016059898907145777813211835093065213,148872563039988076961611794839518465745571529181823659586057019608495514354412776336336010688652405722289108452003794602675687512956473548287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1558814817530455209966626988994520984285643665304279076165671866283930954563955401554580748623254179540331126202421789034481127758512997177550236557224545823894586429720688678710031962020266354726640780526378399886115752445068312353833304553785808734964842858541099680216307134999772872599526733787678010354231062721733092645522771671867891470329610171531489897994439062185388343970328034351343811963683518049503809779998288220272893046140180039328109599512650016417175291220082969206292390927241485378935157253026344988299032364241763446002782588019203244541866446669121601542651160508614021847405423140601396339165457892342766566930097862695992009412338253487316941399658604934850260688758843548843751591721511286269588619047596574218888311191912030915927663217385111172198545517728938689569986286764712758513511912885840574501419824388874043728465055759037472608757334956814899938853128597212673747179768951289398755540070268535211597615388736374516628674957071621090078437579504180605466601121196293071940158092852827746755381668803002190866643530109985846098661641768310226283617576225329870099660127381537864262018701937897165427286162288608277868191799215339216816508923939582833333320681132361893728759765496319148636098355614185888919263416676734773862080427804599005341270209802186854017346117521136492811016535336317681601303227979121245335917955485953611109805119206020169994217822844014551386133456666730721707854009365806068816230568611798915177963059174314770720312533571557332604566651934196433585754241921053281956774836999968862530857190238155141458826499553243814551471361692839875012232809656400480912847945579954960353674111894393676757193234562601505613080142978141898047258696569611053966420673273214797196907603854647904151401409965521970580705734660027644616541020794332593858231624221739476559759285053624149402885771826250360174026755141958171669096111991462037466870112600897385826329948101535766864465693168189500609120996589201124185416226143839495277850840600226202535527450325000233850567729510039254565609402953749095543052057285180225825701512092863847207150667373092991454983756443777710075937206860769353405959397321907864368990471474580052799050770663164945242052826301506976278817351490124231368212426478015290642165437356989584032757377499910805130665347775591779134651747357220946551881464937275042311070141923340464517558513923292893316924815141820418136150188693605313054106540771056747728536166255499039240294942362889228523065986883760955560550224380725759701822214852121565157408966192806162691785363327937708337261933684482341445980988376045494504858081581470835119710435331994120070499095701847995646150776757003023106252789807574476081725935620288142500983840910464931967258949350119218929838967563376375339378474433515552416364066086090932023635579099031801289563179849456488641869181641341161486278069098916721531057624453011030323214373980856274678211400537930944482494120801950541139121389011970356273874707400713923852080356588460814035098339386196998554921425206484939382983436)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [32453915510861569230414072198471170,1256565433097116160080590954286186997465041632364300003962869013147509508731324353809206511304064838508036,4991675297235109457012913380870,40891873363218994148024470375013895,30994037522091017821628415673835016,244591987919674398055284683396248673802,1512245826621888455213655015874409379099268209601696523825467854151118967329881231114524546157685018906038871373371760002149118965700918841024016,7009608242828814484513173037326670609512314117655899603949301991374803080291334772394941383037866093653892630,29856964820279139865489271227325975,200727545634010967032489831789606673945,25962742157029449979518614372359708,40891804031323239267119471429131805,1484759985806724294032754984299776886028665622594068002,46825518616197769787405677231235006635960620501555098592421988085984075485,1026790974290951742691819932676076787854531117909573610726217777985069784132195692358228090593,29856964820278696837386727805329123,40891804032533788688447361241620196,7171536714892235045580014709345341901808195542800452347035116464348902,2608810269265688781118967317744457423132746733817864549264316566679858344934612711,13384316479394845461707298798158409562913912044482397061669155370508190746120318358585859563953897,190366609926386249553681700192157647934249507069674,30830530399281401442425111318011627,13384316479394845461707298798158409562914083695957422331282711839947572336401569508163513435135725,1227448751448804705344497701356071503204300770975218217791014401033113747855881596480250219282884976549615,60127295983913889598934448265267547198032698643001375159965443050285991611487315838557319299792490321078112067315,281815158995071367797147947480680505076,83127399199076312058671152022964499665176686827088521301587345264039310812685335093022818133507693906050269945590,29856905399157844463046439606853368,7798457533734377778754591945809290030321603507226476989454338636408133040623799173019492610626614308632633083,180786690887019920381739585985157635836,2177973983284185192088931761632634967269117,80356661767205336419247791762621884832238187176470805066391295,40242687687381390667784776989449985,3248500954916242623680628399875,204715715884220399208252957143729348357,233962301555014422905876326294680805126,1256565433097116160080590954286186997505493071298857882590046896993679070511428076175593539873359454641927,289791501119667565757524826864502841097,35374374528327423139978554136731402,2351395859370852429713021154040013503992504388016412921678579125745728024995264462317899541450921225656419760697293180997084666502925,690804152375832307131249867729486110002820219654908819357678237784430142434433110371247778002512570744516066500779790,2218374059200109198117431921355701472544245856729502373726025515800022360423248670029725538042104835250471725953599967188849654865679,4277160454942871085087242247715930499424264845828353978445005986536286942500631789726720701284931491221934769827028770577,26611551483382321892399853842046741,265859879706664532434231938141869580055,7185375410830948488290559375289855715701525100336073630201615529123610,30505942512520064722319259318624028,281816538684260986054893112661829230366,281811264772426257750606972362654228256,9101164750077762634403025939853779854470915022252228296656505388858246985795971665564303682261852364543729441,1110982025155964659876946110606020240896976007388755089867597799605166800830103414191650535225569298194292,37731245291593441149775141259625476087132188159353997777570589583947172553549449319466707746168447911482229890980,6106105830082156843806110008421304180274679197751233224629,2167055038533675474661963582470248229609398,562244016409584815525942551040632064829634533627966067985700253922918235335220974054268647299705735323591,40242806545342526425341584798556104,25962603507745049890820435007545290,29856974740725743986936139547647947,309095864752891891510433653066957460282033699635403604202209107127457940066412469464368644371204117289001633173315533,418008982885233321823160208108103839690483060196945996820674781143,9248152503702458867968734598663971952933146320978024579761703478604579274538970787789432083993719920163659747,1916619180748385110689751785570895548391396,37731245291593440148523070027793537020120689609622806544908638855691522944873806418847793642630666073728570466291,233962301555033768375591555947501166580,10883787341234576286149928392920521331125526520,95714720359055178859502588398909530105,3865005624205020700677712491849809401247333689279330424874440801039126479803461380873267502171486468480520407870227515920983328666840105789738734899600901795395673570516991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4355026397589198368932049049945675103124172858366131342119333120851882744917869482812462942033369664244486944285786692796012605749211376576343195272043862577921085893217992617914863358973804653780754414008213134104497073527857958819818670575320205707599281964319484796720711119132473360713582861973573823209546970949338115767451318114923416845242410601311715906478844988385031530779543678471904488172528660177631841250716912564381424528747920740516128746419414404713899320019737524920981710627970249610746861520723184071131861612125153197517647622372878930720782821263865986548164373584871329403349055854903622969029250076066438622675914271682105376812145589053688889429795721076346098151659966554212273236643321893315537509101226365013045374280021765075492347884199644208939595980869182132829276829052758451585306874541688566256068046482966789043994933054557086079030264331930191230027927337671392718601430696800073499111418174324312674912369137845518118404038647172717283769063052654762812910438104737217573003767629911902643304198589482620113712055363042322721073003637533640236233936942784928787574981016866402780586856283292181713363325478776277242328355723922523402162443249897061337488448192377773021875976438255229391283490059346656218668273513546035127764567433250860757639701021849747210004082568614884585631136541351616724963767005984936114904059609836700307302454668802957940259512307329602713323256880477493202993974392492528624333682498628428338034555342426949000951544324817631279872174625581424022376613944457770298429955206658729657223106346750575253468623801536147828955591742711088213518916829483047323196079375572944838614947836560147510491088885023895845614601508894785341582153780964093568259324374880573898877299332081588500994042994515467329904388630130567671180505126223612292525289466877810074106640424376005704406095837389930139711313774784577200212440116539213690172819990643281425314763667294533331183840196987281799761758990575269479936123123788676709444027095569419795194047789781773028009813651517208007740168475463373826559105955125032720439636147133982508512347747213437078763293394679365967510683415438962516356494704297907823999320007701280201467064775254014738760309227360490108483466177388360820230187782014514042432627236025505347899786519550535941051565805516165562259501472253963555287012632737873515134133132321731651037841586960957187808709091641323460547813118765429921087934399197804245168702900307376669427656527161650775689607529712216827445385821473528552222804868233121667664934102620892476817774374163794213566304460355157177942002456452735412872641270087682274953012092685895051314925034170318329849740943343494815338490506069657174467929056932125191654357924365361913028106005464587092612696763965368557090155550638855291335748153398414944478666130994718126398965422106904233061553832768065927286274095871477364419428755662224883907016967590073532903295165880562980369762175017723229286406676096116624398270961550225874502819090503323095592308370927311156751083179426804971250944778135557823351492018129513194289818648568424536743472)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37484250253796350409202520289419290,2047223135191903618520267299262598326525979,1227448751448804705342676338096537798022063598536511808185876979599798215820509892185489101175579236999211,65538338094624801356012170481538363920606709762759176479089891391480697181187123437480281585730350367790143217708,8378056125722605512704756677835891795870301436024360393986397984199371583937254101230659370590253,271180036964453118732862966391112769583,69453588531314729911961463331227398551027484305695457790976894454289303542541087517040815955180102044,25442438902963781561741667956814499466584143562227512212495092374240183730197844974844331358920417558913823970813478677800684041128747431,2562385145275783349769131428347746132865946082657360375798863276109613193713960401165197076979403823179797249522965520866,2323979985736030079005188196171792428072769679600069958298231760872930287881763799321287845868850905050505512617110268834136450360161518398407833602710504593729321216175311083278541311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11245074515121570377261514260190046994413515352278572051154631933814773685780513995425269325629242697065635563917059308548220408567645205313982274160324409821359801602678700492462953644148467828762380376729146377879773061410902457844516312733893751807891806287640662682277990868733718137156147363794356102005140840320648810971106286575785368648099762376904837033807024792803582378643675959792759156080524222601187270537930881863262353042262928791013751263027770394714801352609796877004791435170308952287293918275239429630839197728926976811766467242513564107318076080408436043367498194664768058517296316993046340208984274878408463602862323122518795133422510434380818285792738251662358551559023796899093642252251264563366329387303331094589703912889994708614971807876013278988903590028996214884084447951859356182134851583738574949576813777336382723845501418727241030906901166172392292768793705193985874054063688570753539793792458983116904256926430053340047636170071241703260733662334470465644305371932830314988974014044239484999573184461163909285622253710030755268362520116075683397554858219078733931175020545425889631766598474007368480965484835746553480415199435013730094342316516085425441046414904990518049967694306452007368507321231214262719000291985945555651692952007877946895341241916288727368631737293668107260598909475292859841007165192616906382843045229837725023196438985367064437157545184080593659144049631041142711900704272390362432673868805692069387150601171383446013996667618461109383874760710720020585055336022359982710009073163351810743973684288833368754615908833703911134093837914206612869645198471260685494402721404995669611010635208708700773736343041962168906447050109426015448764309605812086007071823438751049604853473133092472019834704636683636328836879830345531465282895463868192491068963267040075833095879588567241826436044243001304601188662406055974362289815343615743410680223020931843962194160953971828184781922327475466291088708726724819906869267822669426094510027366131720003841765385211408621944541652738307462094341416297573307356734429988592937674289397531729008312746602265382458411968108584448390840965847229480658212554645221543162119504144262801507721831498115118510568755517913550353707551197393950729806547250779261832057293759936113294056496988256617253823383063727959764415606318538394160028667243377122904073625720225782032039092624255902258903149030301374372149078925516226870883051176186863382939878682856079153258917075949029948217957022359272188507978026355691312448414773193001046721574037407883754156881252672476923441439105921997900614810430174216093582963930754956118834784201042067463713304776740821317823665569225040686688558026110492295496927839337901049154414684252761174001983499357787193183835907705919242708)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [947461099413453892907708882980683685306912,5546266388730122256304889307733,4660951428153752199479848120652298902247509990352013648029140437571193549843726913816837201743791344993804911,4660951428153752199479847817088045173396300128288467728958443077266244912561273975337679059707796622353212151,4660951428153752199479849881233037759621816026715462915342570473513998043281683429398273071033082137341436725,9101164752265113491726490562224316981515027804866266163850017493248432398748402570873213201504950068099261238,312791155502575927444594112343525332341095391260099680723723908841039976274327191509590025100611557883204586721878871,38182514090475191917433272860150386216425066533136399299818636393838508309301295630615881285050113903054752424851,38182514090475191917433272860150386216425066533136399299818636393838909739053740679615889894249930476792689304561,25962752060549764136460023461880818,18198584219499141354782983621816391905084711923,21905774882800077508576728863319028,30505942512518736718875538816246774,233962301535207383162880075824964314103,3169263123504034410500541162488,1256612733028181115856030078061232570159331504481406740460324855174897426468352718143638993375310976754685,210880291892350087834683710758487844774300485796169876927772737478578495259572663384286207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 436199200261881111069555726130326516453680819896943274895912154910826670114919398066686066897488389480861560813544868373776366996431400899181527899700043264215649049528628330528628405504139754104533775856971509284328501303607167317146748288927443563004389089043261925553090353141803546113624066167470381746699441481325977826151099706385927743354659463672453518789109662897362060536221268214744603437848985945616705912756198329601213725089688995780658700293247088277839709726868100638071679259036248108994250248574886334169944955229363357747071035013835088675045178431574775051899894828449388201925683635701104047590892327067370414325890814390920123261193174575967352168364612341755859957575602999793128015606537285302870632834908809859124623665515165093461574464038660691149869346627291398181903530979394978424364954701423195574273953076726672322243334230590176342541531295470533944280447910124647865169922627233225936771762337327436489971993558023570439088794593213518602210983103930972979268914381441688198780737310962015228339806097465536497921125343473169340694790908357926473012545927116096486165062177890095760921084837278850009371727786050265322167542509968369577475844980861473374219853753251329430285729898294478661931628902771958439420071764907115578641186627365509769576412483314924315830443608262051780511819055332416173520262489577399321212635749739045643676248457665296637793402848546717482939803696157928019892605108419840025366669031882416115521099491288025114722128089712556925610426855585433887679350358072531613245386040194584850210922450933519127514650030220855128357760250313949094987777126127135029815765654303119132536865865805482137131086447793502140690191594225186512639431315325854089668282209014755793053859434088360446306153199928555717125675187613042655313204915337670925373886042513148692925653858961994351751092690446605692744759653126721539384050246944529624451367760648441169681887479442699744669325542309568881801753854227689349369780065470656034727401660466066747047972378852233735108110369054084258462937498157963201152584691182072711602168331264011232747841142010931215745912349982173650477628318424212024732569238413755567421587485164105599592586264524447433236786168344215242594514003754596340655379455464114873024933522185102054117591586557113460845811436564714155124540625858060652342755313425160140290138445130252238033450849561686318544559851688043659466070330382305358613530940269673343581600103625034341750912207637790553671070149214826592736787932931412834020823686878508945153605166819271052375613462565842849563227783768707641546983204393212130950470847491990129570382050552530875929756213652563609720058195123205304533253699851762914216071904340375114207092249359142161237956999151959317272293602759143010627283291841726888049541)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221256264005116206233316800219549685972205285090062255314506793022215588112536010381039084747,29856964820279730161299629932979404,11539956785443712152900225829091668986373548275492826227544886863329381513116721517939302020957620145739206559037937306965268138391872721,454392566466264313608510114427641197076042168529087816642769962075601463162560617723022798675135313976491283199403226,281811183622982011441178769421579330779,1022709939812973033506292865947783976040666774736130575356901330590684517299710843478603834588,44542132607899664037323668086564061,68633302812891650095189443463723505275653877821329940752304736091575149668054624664487507159452591326,34400779243598298606864944455754975,8378019454101313416160167842193697176923016854001711564713831823473150405915975519808991195669728,366255254297534029429763102288162458977408898938949149921921873264042748027286479655964028208477535365582425871028401499707385057,1633827695238628596399816747822071479847877680515271653373747370700355813386534208837953627362,1633827695238628596399816747822071479847910607051034490618317311066873286705754792256197469411,60127351070437190593921574265310988156186879828960295892098952255366377988500164893583849118901454889880687584484,40888090232353948791050936782724715298998316511900565360174767784909865605799523445181345579389660531745144022245,7339764534965777760970846253427343369312419812956421212624341251774328616868776457893042064017883014851831014,7339764534965477367422067171058470233909531229121129648946660259600715537358532643648566002164510906430629095,7339764534965477367422067110350069161548725190136021825798903599955849319598471850195296123367932747684357352,895967350459652998952889051556404926946865866932140718412036642191653648816729692734167066496705046357225,29857420399139886651762124353086698,334955235183443548496289274124080867729394208865489431430551697693981619042709698057173304090015413440296193177527531,492563259969021465345405536381427797130342482749137273262319249379554842082395357781901294483715077212872342061032684,492563259969021465345405536381427797130342482196970587471856865211713242380485293824283384755567090258010803712140525,492563259969021465345405536381427797130342482749137273262721081970334205068167783239196322754133379560621860020397294,334955235183443548496289274124080867729394208865489431430551697693981619042709698057173304083969456104592146178352367,334955235183443548496289274124080867729394208865489431430551697693981619042709698057173304090015413440300592297780464,334955235183443548496289274124080867729394208865489431430551697693982715302785734867111848802065421287987719356654833,492563259969021465345405434526147535596310099641470647742942410055585340523492117736896764594576406722409705345492210,7339764534965477367422067171058470233909531229121129820586160836580267673493399684483194567463292590994072819,492563259969021465345405536393363979777822543458117323933300325251725035598258383533175189220328003272402147819496692,40888090232353948791050936782724715298998316511900565360174767784544490196466797877939228473401925292040487281909,7339764534965477367422067110350067351855497762887945232351195004005053953114039645364056763122533678331307255,573444107586085861766989817143474025087253045096992338313845404729525355456939569351536743093442317493496,334955235183443548496289274124080867729394208865489431430552041029860397731078090552957322453577926406587525586068729,40888090232353948791050936782724715298998316511900565360174809699681723993051914670368761242925256065708049147130,40888090232353948791050936782724715298998316511900565360174767783448230120429987939394516424132109510642535343355,3307908781126934531351048037628,3307929335227231365467203904766,25962742157029449907472015451137279,669741501052793603087434263608826733372672,60127351070437190593921574266768063935912785222058192242325513708184496527037630326743953890130306059794009662721,1366734840804053956537292051786639048025346,29856964820279729855037263085741315,60127351070437190593921574265311010391887510033809886165998137524425767715351994886803024644406176616756841391364,28559851264039846546127481236923653,334955235183443548496289274124080867729394208865489431430551697693981619042709698057173304090015413440296192909092102,63885019202875323758544743221631003179713877232908343747118055657063422890417211739490601820069673247256212514055,454392566466264313608510114427641197076042168529087816642769962075601463162593296128928611381930253670285871889360137,492563259969041626329228299601090414296075736041801036455310950364732763551442056205904135776145501307808507572102410,200727545178449032575217684648743707915,4605887303120498213991250434391567214447294007158757031944397546714700306190530313380425058049936620391605516,2562385145275783349760928770837823974867233533056528121869829365420657332435946683284333550451817847032027645763737724175,3479275619725248328994404160306048305324991760,5659071313056818699322855070848993973545392171538194469604449154670430571558400028993648958726888217484418183454649328913,492563259969021465345405536393364040545510975201724085383641523374958688039757938652782689183294753188472106938115346,3046582858290833420408213437496427648932227969524150447835368969587774994713668621575353197621913449726619530551653147923,249129521296490973768395864238007028142694847395561162150130566941111119652908408900960936173965519925278632229455739073908024596,270801414913318286274285717724562645659979070804038341920514094340830947327855223204046508563898934624722952968747384564017636630,68632735367997957197990580731184779974340292319694829968118920940659961237807505102476937111741244695,19536142123488637568841849446049169893148976182728241704708535741778302201327048509272578207726242804924574674585124473977039524708066584,12357666999156352748732169312444354875636216308964130270174437986518051660319502577589918187087710792773409567605357569875101667616204057,1073202298179179418379141661672408461756221823425086867263506040115102245011841517380594297845272414695526479567109601835536965488370751235007772,2351500105252735280752868542039689604024990548212457509227044496752352788411741613044046192052731270236030083472965758226084499924253,568963797248530267438788307609414848930017151432257190215644371161237214447962995262289085460112455345439,60127351070437190593921561831744410688464393676674226343113039023900583237819937363946418109990655233591850673440,22124517204281469781004442167215627727972869409,12677760970163748110652309704244770722722909933247838627106,2351428353329152771734952057773395174484394523415680322082462675614104188156556892861160629556570385351098251704829381752576832283939,1508504272357953216397969886772992538529811561152847933370903074660932377411213370876376775134620909821348097469673397021408502064420,1073202298179179418379141661672408461756221823425086867263506040115102245011841514089585183202860329939567765963925394023935454774529284710180133,492563259969021465345405536381427797130342482749137273262319224859626188228173624048348860078768139313046387123397927,3560993287111205470227419909141048444301330832538460924385656324341728936566154094509700150031692349838550665148701451564,10073995641831812835977959593536033894851206570577385634462700548669144753738523272863245947278832652079179053,55467842586213905469788832327592919564946553775523415117525630136181953054521075992803036258007803772690258568495,2308641084901485804802017724974763561198896,6770976878199939632542582071239370064080389865176198134463577897483132230677613870179784309605916999646553394,2308641084900911383697794528023898035070259,70273807622374545590276755329695174797309076129064370003830036529951948516441562221858028903672685876,7504889710887648625268405414157078876624589746626031138590629829555189740981056176711623241116536335962842423,612010661802437164654507566777787159154163828787338696496596128940682818386363971575779526080127453517816180517217598,137805173750045562542585818879137329472872621630200019208566110501403883204186831513716196003283051839,29856964820279730287382827313308993,83129545913780878765606019751383262698100997936539292574560953504193518864066553720155090022891356344843715585347,24989711411647998040291584386442564,690814674250312646380060634116012130696229680419534736464156209070133354846179727909296151502237997980651072608380233,3179176318177092119632185828705,719027515827606466318850933525801840743002391581424737850803386020691561776994868854262894057642835158483,253903155390880393487528398829653042644,213349531766621983427698162449648821724,151204420683310192980107929971502361117036052564164706383362449429365625490106009271353445078498649568,153389335094862812509837762974719398970053559272397644404760855844957181393717097651922313095904601569,2285714021445709540016657593825757242476752611110395403998103038716158011825949431436108998116,217312484177047974549712286669718766700203311663118686883894084250307582275507675787093659703257340109686874685042698936077362674,26527614700995347802494883336548562443583177101300810013218811989893041470780190629082202762234404421973878237294807899809270,506638541323261364886844152136639127656847256568739734998117866597361468974591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 583055210360535633843123252035586279615493576059569363350064336874113737335259731020844387760539649663332752277657527569830514837860472308228424585451332442008265727912898312939445960100821353633547139482975611539957741877841890359497353949952525367158160595592506914906894671534357961541975654628498588342594521543534718175718840250017928525927865169752322044630190869051652990070127696985722079369909090703874026884857075727413516351379557262461998613064640817605159870458456063951086754278474378121815775588121082376914096919594955603890195995314923559722800743171597538709108025439418595926638671069963809865111903600400343678168627800251914000481468003564363054178464118359392546070258512382755822532795114237776015973134665724351299730551248957262872299163158780836974626786070729768209403119337032408719096802361013166450462411455400933037483978177253072757865962765757172231012631623917161027289800755934656261143386827430660733179390613834409127338487324163620412142681672913051029772803450333905690142287262406162040260920711055968675306533834527556000469027764377878101333059830958087879845550223494042927333884544203576790225143534520791853298233132295352483710988465780843550597108171383522776763320620172459305229280710119931758849318284558354591871531407200600311726560901031610843314373580671989404286786981866446629662491972692726251810746096665096735880757190853745069991963872811874763694454247825626979964975273503481588652985108565561332501625610135878113627200456320657664804040825299243608983900880021158091681866091179682377358953690363872259899706722809176160262414608588612605706581146844695627894883390634163344601346671438751740995881325739877115103945913667226994779650720290268736018926105026164565645633238702610119000422724584462143900119821760978436082036664694118345151195271137942015626556837888201712907435371735924550708957579761199372215046807680625862762152588591017299728633473834156046223121706885039688898231271166217864458641571829657942639755506083998832098439919456208863865833594549827033188507055187644746458516315973221457264257109934010065369379668827306783308724322736863491774869898735192242561387906232411510435440086577974834504552324584831211023601646642212278719828761280073196069832829591167823156626050973653105018336165656466918003490324487781103445865038271422284404285626994691970440809600345356960454185150488254175023523956572751211896476070622175870752164647388314267409390731496986315189408518435269945211281618124854900850034240423473219686330304983063676493648286090435800606954059357648060837789985173821261713920915318050904396911231629590155112831639574253907110439007319692653164421173134838843143327263858945874965401269166447975313959144340100530018595601488063449757413996250128976029185433971513550847412165996247964635564731557391119019939763635113883622631698735146746878365046311127814610354246710601461175955891069524893188223546148501761084522879709993604008081553909677351718889450584865156964683768174958120035611035039678355570806604474051168797749790803569619823970637662504520098709315053994660383338078961018332524002056343860192504243416613866958945156388299545626834031871822813)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [87771913553174617470562858096411357512573534128591886944678147698297488430332636586955539858919106094,153391671408093204904480432198619982482387414140667382487884976484971385261298513761018655702475974250,13384316479394845461707299129496177139661179933806199490246512483208967099502945657322866342995565,719027515827643135453223565380422903165151774492183990582918555860240369716824943682012358787679628928816,5890273409660052565632807447596426232422218158822219173382108890509011046748539346770087557713835945124538185,5890273409660052565632807447596424422728923336639971250855268809562487618323168692359973806643374800848922468,21905774932366479032794878293682021,7871567628269371976172495458911567705298654956795986028398,5890273409660052565632807447596424422728923336639971250855268809562487618323168692364810248025803238030813041,48253119771935150617663958610709908870995339973754644487006362087935898569303398333659173949889317280081793623995,217312732224351057252923109173778609806052182621607897085183095294159078877577473341490213310783927766028909629712131758407919557,1780225902381793072636654476819014741466582388074233021154271965521107493181047621049951966987848362134508684116548589361035030407153,98032097884801774571369780754513415042678355098936461814230439381653655526987790372156758971451939239968068514634451761633141359121862073841933423817046537271820005281243393113315534755178495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 758003681722368684220741063473558621797397160667734951038095698060877603787931635754539607804237256562945840131134747974799925376236302055412296510809750342077537056595928507061552338085171961574809642350624168507407104314712322206970643544748258009910032614358143278948278530444014511769453992694220452829507372736955544333098800906687512672529605935649356423891273876961795123649980133382449998547059346151357016526151923836162679502541338396079891330804747782912907104297588387524961153214275075883449341226794360389891720118796720434072391126547161494324787505561285142592451844185035852959357385106529936824472929577295428655990718383541739390506216321126502040054715198406050659872673244155496113349587585784224365357227974599433998825333915491523084363156012948927759214679228819121227245933462194741988489806081920061504060226424078695346398226604987580727240159321015136317720248914639547413055552818761411426132431437000815499907445029136270760351893377800200723001651577159263672788483229609700176131874072242439104481303279025947891668002505136982147697325151521885249271337154485172466740875356689338164865274167305077228958937616744987379896084553424462036259757791025654793908624716499200142236466592702016751759928300843645553135669284628384291345695367911393500754475551360282083999041916632669048644182145685447698145272457787712906314359614113996829718596423364947796739810880391234869127736875837740126154728959661755859835107418325185959807588265605089914710775086849671503618135927805643222872885377264407139426748678007473264281433211159149560770012466732805415822709989343703317894688826175402065215363383138950697747356521627080884855180995474889186914898624020947620518911025534594669655448992075476031547946092180850747446647980151773893005830100667816597623729763047318809145051005097300603018055066138352645967536083580696753520833087817576332709304808649576605057891844692899993768804969906529947282987090832224997573587210777812228896664610756768069464335200616632780691388202356635835790915565452860781410163479514631637121373674461300983118484399016584560740715153687691090264230930659836925822630038938634667670985721160291866897698149190512278629124408092027034820884320649739217585519370265720071623625820645661161229412189971580028281691449005069197669985527561245156295990409318305824521960383440294629324260704419981344201585814131714181911260500228313762438397200077342292298023276348162520700603895788975504391753146296768748499680189298177752020479457198291456705436576056427436419041226005753934787611362708029687533999218884460163065748611226168210392726288616804173983489363315963223869691015311124530512932766982967140815074281827664168923670097390055681165968569223744619805822364822012077334079573886074060735514948)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10714344916159010921699567638722089539104688606936570742008979893770386985525591975013562584246653,5890273409660186064822552504698903969620078183304852106818000006532229079041172196325136121974955912827349377,395289557171672594790091554277425776368422559623389646640847521969232880505314801806063708096910869882706678767528324,14317769954312973205124630093786922986149161364,109646656912432966417030388561666274899228842984236960544400608343559020835928925350888393066626001307,1131158866613142498786286940276288439327075362088293331366518751138846166526357120200815271383086881941918,10293940816079268550575683029049291992135726673778827328763481482246304992915278295622273427109836445771213238,87771913553174617470562858096411357504345609068024387518180751366590520215161077967056837092258720207,719027515827606466318851111391497828975255872650603405154937503215514090993496978049077744528248084212181,3712379489307102770225173901430834127302137587048512232132878487211291174889016612344369945851404468132739086812545395199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 264722653896370144127546433084396580726902918210049398432927160138580912173699771923607371111335537026688377347779103002342351308578844502067626688118908485116721390896152253572044447219444768712050524243782627667113443204555182996913093157863000150210604977653660285010841491328776194799879431577316822752546744796718429108187031632742154152955120582802551314607375813680624644638534302100769568780314029903252082332735969761966941039923942566535083781665740449615938073263755304393945717509213568235696469115663267808105545885769967485891212617347258326746875599669812254653585212826430088937613265315412136957892382985618349158753420503638007681569984976059777880980603494460322631011518415153584453225017568639316396049809901211868350531420751481689787540118842341355835749369829731512572059272387635102397142495226683750606153949693717779626617259300835352079836840046350663512172755374173147566688436058903833318676202740575614773236333106265767298995725191079871326240850502687910484537036763466154791669604391286889119876055588195033127194371079675030887392951927618412767899627674966116290038851795984577578005921742253201429284328671632241667323481707239872367366067117443167234109965764086006561075681484613992566236254115691128222419164507367633307030619620046181682306813685410844576875309172748451611334255374474403720769721982888729972411153190076753308847206559076634110058644031671991475737741796583218414413615098020765441682563795053745133086863350630668163335452811597880887951194908651719678588802348977567004126905680807125290983479918376765795296212979706549821160102306707138224222912005126128158843460598646164968139921662810313897639642862720380446840273098599263890982977843506972379945259081429323588482325927753506275255379395058805715792585264432534824816085260911010005925452843792062498783047861571678527847054708515209557451571436923367698855491927819760840146320862093178637709200213645785094745283448819555400757837549759416057044667302927604425338369125166455468190145677852866008848629291903743286273388844333582580444006557573919824993845768659765779065044168104869606600311474462252608190296746158896189541347767973961975363681872938008915718600397830166228532113030659016444771902265353799789298322504171127881005963212525887225026544460129640758482169878766925388173855806044630737645783562854964429374259188279840426642269903029513155921549663885616845202970079955712919117288858208822630972015511223183652015420903468694167148443777262278942492617042444395058536519432338090009549278216881053734898593946998248682967497403336521968416423871458258450373807349071000131789086831888784594101624982844735829155760247631647739117354186787712515145653261259981919723067243556860019358386056106475952185877469122397652)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [43893620448823244052956347889724079,10714344916159010921699567638722089539104688606936570741965423750804506862202280025262296253180716,10294451496198709909993414992516387490282548099151212301266153647663685610580805230424277831750628395754564400,9101164752265113467279572047784655267541790449899703673678100573135821027091818803802353827813467144281238384,87771913553174617470562858096411357504345609068024387517556319611995921297167247027327138970705439656,719027515827606466318851148467582910769134116804149607593327744723772848757857740351194542901693497060321,395289557208411129163166071183228377645514434107994541625140282922726199828075478907577634153126793515022756954090471,40988708277047763476915269528878855820932264940342800643392425032672053631754497201279031135400866442280973709650881996237810,48253119771932689793712355394711736047908455141176495208857763946610929959800157463409525329098464976880435047420,40891804031323239249105072918670333,84176372069596063393694726994294891548902774884189370497619854319463508120229756459825395893619766664830606486527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26066070783749245348592364174478479956014738554795130489567367584855584210722277076104330869696814259309393491597388762938993257123421633739278235448079891635158431140563959234758289232737396997637581678271192934202775315625922953841932635130158452845286966513406578110200171017629722382097346314084246444510456801739467639537824523488872268753897230623864595535887226212797053837479297813308637631138749029653310187870785154624052903075893845323810438771744188398622759567491858100020320173500750521375370716137926391984394884842327451166426647517716306174286783199106380546056118859759075637701010003016776067049424848470129587410199759326902725382000115126244127162519799929662061118171782864577343503769999228131029157488420032931079596844897262681162110043498203821794135779439445374815457818960238632224217104346124516593238721425526937360086142569067095976376823202585906486266248981328915366920621017111958773396720025318078515917424138378078086033013827220449504389201899452294737352241793801265515165763042031047999203523702063446246041026063757421322608033150313964114022259652146497216704252935821295559543805726399580298759993817760206641316773714871406456490243976957393056886733133325846261341689679534763846469694335655214326299823205675953372622306489989781706253901736054382185556987578684634125322703312958349896248922300917302555791031522218874405386488379348615259085954088529879391521140818044853785576477791675757822486069949388247535950021862894924789896695336364725641616431301484671092116771707401273315435905406608299839363085034785197389529263277394041139933081797399562175478432826005320717036005996771136303606615942938017501640007023212990038706365200114650380845622940698765910874064555687314255738463110223828926459740945324606327696665491987346433708856855726920396964931454710349164220283342320307256321710719272314471513066945124718283812465159857691827591133921830605077978554785295949147630575467244190953966912661390856352704153881478552274029291719569343291906944950620530362497327025575588415957922896358060203794273234727657537055680182159786517968124576835324092427142895343556976343926523797223736796989046851051734636687451715319812983025432727961099174891257027272921592051084627417738721307662807529232629326507467238324278169833560508931771708838384003987917509152402666092390956087624371581228945123358331367952636335021035405953884666074791071099044898991803858177194923925350655092284882447871220313096718418437397051798905935177629660909891264958148231696195971335180510078788120299564259345203848548940424151333293751361865305018758222609363300744196196246552557220523118688998003154322788157005397971166090951921772050282436311340180591010431253590445278574940106824402384351713029340524827010949598678893)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1307903432148316762902779252773692570691490308463936858140769679473730096712445912320424652002,44461527909256959555468289969859811,281815159004974888111431009471082802405,1756049853818697761575923516093165667081564584194016072822709176108111437469482345038377757951,1287211732179710479923571814734013226645302157484764416,1256648002446118241923310584659644841803847824338479893510862220725925786960464808080400972525290473499910,10000216205084846429903465164405562701233468879527495838499999630952756215395451254353038053038705877977246985,149014833645296788661233561700665394965404129291570140370108286600197213023047717091519190221482732811,13384316487849644044957253876489581234626607198550528747489506104540428464355190061093747200994575,233962301564954213651421275944488283460,522136709453297291401365879282424341162469905699789370603613714329195853133876530507769560207391000371730386014809424,4660951427059959950870988961036042332759380431648289414802111107413068760836899652016944879546041391443455316,289791906777763158809924283651164089699,111831571323985585946678696695950304511558507730522704394331679988409123948817816201689291039487143270,568963797248530267438788307609414848929995759069444840848852618905087194423706379781643407650269308235112,367550364733101961323340660517142539625,1340496007769668540283074383788242621268313802762591838150947926663400197508659299619359010154,29856905399157844589162622336019819,4337685633254643543592977169374412932865811969622656888536009505062320160291098434278069204700616852627041370647319129456,281811183622982011441178789212788632945,8378019454101313178990830092399249868849198908685277459948978597149778636457725835150271891746162,649255884387178847676771701,4660951427059959950858553815936326442434525258296892675756048889942454983025279645162540742403178124309278080,4660951427059959950858553815936326442434525259943200751190125375012281912820327006659958654866509384619503017,69453588531314729911961463331227398551024872933281840924868868428944721016162790223482323146601770428,7339764534965477367422067171058470233909463825960841334331009256861647384256157447939189347493040014231711165,568963797248530267438788307609414848929995759069444840856525636349105091963874256460393455620349828902358,69453588531314729911961463331227398551024872933281840924868879317980462486193621051469760963184537055,184143587934320460986080308443968815738502387836041008396633049217717638185216337406479890041410881419073295390080532764189371876,4660951427059959950858553815936326442434525258296892479596619659108659333091048438524640840464661803660586470,3308820447454280803268834052508279449997036554578480634600651394163459922259850739235425018046588731537273181507879546367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 41135028353203220178730557477339130427971959307027509578564807382090427620955732386934380728915341978540572478290690212127984479648405866882894112524998424149950618232206283953329689734299656062366164124099724860273883772441025651758935210221234740219738860268847639230386774193525795664423924455538106423310948185714907708147848482811345872749695170459598212465140444668662665340802830405672222494962051673891623612915364755615557503883414878559078980413650773827950386326818720011290076549612182715167856077583924809356857111799264612450417462189209623716187105213205345491617524025561766617087708713640397058453772066007518966023310821469955259491460976781637770945583693705897710076175233292921174994979883590805839061088320544122152309399833279354475526088152954364751369680323182630650881967486059801916664659801426841075733141307210847398774891158345211846909865412119144296279939749396511037261431383680331050349702093237234051582028301305340364747015317275251182903825059686254247704676925742985768512087829685990430275464944912971192991424872368070070359684533573070181132504564483670886765696167106315447466328390711209304165668625183982099617753868968737977818262805917158134458091136363281898848242622756001793997163941036299559566402325522594985167507035341051716505998660887529702768436532511632421771749452916348985018886357368855347054597488753982851343396303986451930142180644297542965819902487483452489531587110069875033298747391096545567802430331097186141870872066688556927922015662426083370270869111612819158478694376493044448378226779941496509910155894474892951350070366476569891069981620250403763791926431208104889905892247876608873181702340576651049319980130805778727369850604769512432490015908672236092150205116053913958645327728404602738856261060381734068915164452347258917791000157123914920693229857551975735581842321955304417067733038559067419059691426570757689338887554630952246932554119456713482963355919351147000450049053513696726061135702816227561775159756929431581957864205380781217210078169760313934439346831402970407915009769462290260600963115734432625083579047220377654428984939029489971598449744767978875470780794464705056863652890454904449651827876631394642977467087861253387737981750856019905939030346926359403700201934664306670755807698488057556372974234532294414061154343275023011127874800236864806837516669274645810078631847794327754268872162815321207359145526955488806306452325841848874981012726069871532410404097229709849745904605180319393399249776144264941040984968417363336865619085696394612497301517305207289730155324817630130633532864035782400715202981446878540414871297588406149892234205171571284848128455880447133416564219295399901812650983007965612783034091981797362570297737665971080611935837491030915049340435078881292540217392596337300801859638813599717261584111548954305911582052576954431471584108635433740818087684028097008733)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [895966529606489682181631956353943864322985040118488712620348952162454405675068274110153782052108223229625,1287211732179710479923003828034530021764528181844651706,5560009608957448893163412974452886481040059078947948101778887982386148967413077946336168743888125845817110207,312791155429172772187613375346414059432035341955072301393496376891395650195359985260807254835648263813809485469822815,69453588531314729911961463331227398551027685172950990164761337199550846187880910640354384275132493727,7405826668992391340346961985551715038307922560545332506529,27098388731364037204315770993225634,4660951427059959950858553815936326442434525259943200751124267553472438068918538416371816818619089362792591267,568963797248530267438788307609414848929995759270410247939974066585990975209742903820990190339769770291108,68633302812897120954354234698065386232011886074646590794085752420439996655794335555310537220624068517,68633169260737477683903426171960815633258442502438813857739879841782687704177170102115338763427229606,68633169305553761132971349429793086925009202508091419886842869398930098981904238175399783899588571047,4660951427059959950858553815936326442434525258296892258902291977766667286873847938160424500498491300731006888,4660951427059959950858553815936326442434525258296892258902291977766667286873685678883595287135099722720718761,8378019454101313416165595596376696373583496743923993810394453854004352307355325094059362123624362,8378019454101313416133027966945346067741422280767522482182419329086371269781910074632693344219051,8378019454101313178994448816043799097254226699878986549934207762606067013536328649851294338625452,4660951427059959950858553815936326442434525259943200751124267553472438068918538495603606848356148980318580653,8378064271379591104320205986314531792660645157044339271484387134013253500189122128323645632786350,8378031678803969752571773713492846291465961079802212593467694451932473971098190310938324980838319,8378031678803969752542825691183517242610068333550040616504376955766063830088325914936346698428336,1022712923752391492226145798241272856965707377473035359443205973374545876256692918678857035697,4660951427059959950858553815936326442434525258296892136269721076428071078323095303721856943685067580496785330,4660951427059959950858553815936326442434525258296892258902289054584970327932150087658024057051006203513122739,4660951427059959950858553815936326442434525259943200751124267553472438067588904772394827912306803357486526388,1110982025422987486783018867459023068992149662755068203651758598353717531776100903728274955443621408649141,4660951427059959950858553815936326442434525259943200751190125375012281912820327016563478969149551583812497334,4660951427059959950858553815936326442434525258296892675741082381488698454415656735804306920344300889548369847,4660951427059959950858553815936326442434525259943200751190125375012281912821057232830439516172746704805801912,77713237930247653804357992540381519888249018703536784774466966201777661769132615468561349688457372340907308855225,78314464831437755110697699573159590167257193436057314661368032690489907279561955230088056632043873128883484209082,80569065710900635009471600946077353713537848683009301737247032023160827943671979335813207670493251083794141786043,9853439018090595744147525354525374912510973189226005152417530506625125752900046260576030282144090605379235772,1191613656427123154746471254725743583359266429401766834408815330722525945975933875660094095050397081251773,38182514090475191917433272860150386216423630915968140983217617669018074055519859623045983260410876774308936527806,75759195452936012136633668281493926060824574656135190506127143346751920908986939223773154826143733693110556929983,9247948663688644918009845906243462397911763754895615237053576618124417390282180316423103763208115029396271040,4660951427059959950858553815936326442434525258296892258902290881640439288696659285396799963286226558781599681,2562385145275783349760928737446723288145448013525901361119197720234498214552768873409728031362752974107490183232440348610,38182514090475191917433272860150386216423630915968141384927575883691593883031326656348659454776512584157312954307,568963797248530267438788307609414848929995759270410247939974066585990975047394495308948279568399023058884,568963797248530267438788307609414848929995759270410247939974066585990975047483629410366480055586567335877,69453588531314729911961463331227398551024872933281848963217060394156790254493531066623436959072235462,1022712923752391492226145798241272856965707377473035359443205973374545876256692918678857035719,562239368134639283271518268970662498415045629375475237219364820127157952542815400589131975004217820688328,4660951427059959950858553815936326442434525259943200751190125375012281912820894894315773725386718116558516169,6752628889272019060449695504076953368554017323870489073166224802390717647850969076628977768320161363116797898,568963797248530267438788307609414848929995759069444882761431332719419014483635310277863263975419232235467,568963797248530267438788307609414848929995759069444882761431332719419014159027622518018336705075667382220,568963797248530267438788307609414848929995759069444882761431332719419014483546176176445063488231687958477,4660951427059959950858553815936326442434525259943200751166180132186252399409208129865529541716916333770289102,568963797248530267438788307609414848929995759069444906706674158748932426251677972295763395937058185916367,568963797248530267438788307609414848929995759069444906706674158748932426495066883912067968302401219309520,4660951427059959950858553815936326442434525259943200751124267553472438062936038849962113357742711272011575249,9780047062378913455775979085875708130405483109572620156457927663764744220865214746717789688570676170411061202,568963797248530267438788307609414848929995759069444906706674158748932426008199921741599330747874451501011,6752628889272019060449695504076953368554017323870489073166222975424468003428198829456793999785701563152052180,4660951427059959950858553815936326442434525258296892675741074708471254437847912461277925975688966193151061973,1110982025422987483798775884738433175475984429420879845105314146911429854691727763692949679678485988224982,4660951427059959950858553815936326442434525258297294459357854586225074876949675215949660248169737449082302423,1022708945166500213933008555183287682398986573823828980661466449662730730980716818411852771288,568963797248530267438788307609414848929995759069444906706675095396569635548786219004846121787535877320665,9247959862959268612618960467185870982421471692695440140677371616967128291363588145281744759797722687144570842,568963797248530267438788307609414848929995759069444840848852618905082541476654308652482161862394828140507,69453588531314729911961463331227398551024872933287836004674386437961211589987212844662096896769241052,453161253772626986133126394424511709144633425241268604826205388395656601123920089660730382947308355699714429068357597,312791155429172772187613375346414059432035341955072301393496720191356199135426736281230567249707507587298945912647646,82372746414475313897220066636899442905191997943721104786900476698001575599681656630217435282331108536287714455519,5215247115260631285475743128705477926293798594309106408438491433035538760131508134699176011757683836563706839763785986016,184143587934320460986080308443968815738502387836041007491565316731070846851954756821503809398501940947523904782531101095960358881,568963797248530267438788307609414848929995759069444840856525636349105091963933680000868806980939794198498,1508504272357993570209330135455060303166560051776491405524078368247640660178898743992043523914696123596649036740979453629369321369571,9835091029162675172054638787362958216984600669312658903436618032139314081469681961921061334982876968920395748,1508504272357953216397969886772992538529811561152847933370903074526129353066345526491589985526456171949945965871551524821060611583973,568963797248530267438788307609414848929995759069444840848852618905083871110298285641388474133006702981094,4660951427059959950858553815936326442434525258296892479581653150654924584547480698997576808515899829002547175,568963797248530267438788307609414848929995759270410247943628846529936235681493727699375081185871887708136,131006139914450612595110066122120173554226296804820174226502202162488067018047059825388816308576777724016966774229964250313875436476320296937,312791155429172772187613371270351963884942384463611005993585408391924284382606823854853465088920851866816547775426538,20991059110099217201241528217163557176487510126804183950382855513484187903907919244025106872498295740550652950351194861187051,568963797248530267438788307609414848929995759069444840856525636349105092288392810118820182403505849479148,4660951427059959950858553815936326442434525258296892258902291612391257954147956127962387108064344808737583085,131006139914450612595110066122120173554226296804820174226502202162488067018047060227123327373324792629855978342718461010644070563914356731886,9633263150955548879032886548576374566194502950265850164538721978043981156795551719001308501171628126471565295,4660951427059959950858553815936326442434525258296892675741076170106739801402541472542122001348047437452914672,568963797248530267438788307609414848929995759270410247939974066585990974966274760414655880914809210908657,1408686131035609393664578348277791624313177279723245389104600447183762391737856473857299298748346080832196114953692359208536226508786,568963797248530267438788307609414848929995759069444882761432269367056223699613919781265127760130524426227,4660951427059959950858553815936326442434525259943200751124275226489882085486526079813441583265468230676885492,44217831929270890320183774146867190,13384316479394845461708204528229381017812216687530318028834009085241344289644270283564322759225338,285799435537612702230394084892914167803,4660951427059959950862533008941288995937768705194881161039801730752723102469607502535914327669658000637931516,1633827696270708501581696029839982266820735023532317997172411787487772001971399545928657514495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2160090435245296743850562702346247474854371118142383341918473447071679372046244819613744706369188440196872015669813194182993131168070779951037786834517545748638564610033616638499876750186274415398796420560195997767876408264434559818686607255519032090659165261548474118264798575793308056620302740119105351004691525449720840132678969129155967670452010305463912466047281543563680625807063888233687446709537697644520099982565717706637102781787021508961176884519268257988906867344747171331442542300269552232316831174737733298080440679777206834916846875049923231524261492958002621827035839759983720640622877562114912588022664326717957649964265756557650838794067085497014357982374150357699047271328040807397618889876878357873781527175398618993201591604399256336251699837887735507278883078837945653816591621638531495241060355787012423534170567091867956192192676691311756364649670238512244486248254057841405261675115062273787589008226909705613645760457600437957247970176694515498179893164660210546021794033382597152483039259009341396999297412488773948225866289800280002275130155653473942843591925261806687498451262248138676366153663285835279162532912748182036967665156604491935556458725160515916619183382023274211690414387006332502696387138691499107059778573578036551735973463715273626278878333205287731012871837952480437104734115193348046360415575862327303889167994280602239383094401397173095215906634072029907366560749375582898922598284510942137360902682675959564896282553161846168761290493202548013914815635403990390261406830253136295733611899837735955042408169948967599421497818567418031627604656586819603672919061353840234873535129569293664807246812680210511256879551351409234348706644678685137533722329703920970491444637856018359073702050876208805637813469811123564922017889704401568157695383405603894779781218209685911562554101746131633524791433312604315113582319424950876924588174008894391401677515047541883067501936838245662807100152815300930295921120420625868221848930506264881004447276619210543407366958526518803321976728497050076134047864109466339306961753880273010227306122635959365055325356487382412400051644124759223791540542501535747558241863521770546159064859742010241025765114340998288388476234573199466059577496322439100524763731474162532416016557763297238957275895153715847364181895737419136448751805141723133405317217002427990246819498028086879669190406167078354348543687362005230922345931178860184212009171945497347446225528082771064872580215598698339215392699723226444605622648644458315617843200188970760090812172333198664130705192305039136915833920673347207609882591271183401347478913406226957833695897863327862387945810807878424949133657833786035241945395997761267167849337573667928335229210511482289360994908645852342334065054865458685207173039900089940489874717956624869539569172168237948902881709387517853707539490160176884217810880457024124077839761564724856858606248553366858478642763335717451649477254682869346475897648659622206244584216063968247965067460185472724386507610072520946954615518660465698511276368936123682577592168619111013089997204535262487987022585786680903333674322291510847569732360343025972398240760428032632226945914696260328322288501170812796)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951427059959950858553815936326442434525258296892675782987287185068768337851889170364545225385615386849280,976597340324890633762064128877127936719152645861884786189328955182170211462078901646627157579990162321410,379117583851672917248565528311957345047475002879966801977183284919342788007629105019621158170344595447136609743950120735180173322,3722383904491637257080914857391236686446937444590287393937572534125519412942206669174053228050143481839343743322065842225,1633829188361834536705730562919193076459725251450486658242552151370431104674579785309768233065,9048524186843715864454692254182913133136835136427309477997,568963797248530267438788307609414848929995759069444906706675095396569635548815929565789042991518971965552,1220729517222271292711004070544001872203093858493112325225849578143679257634777974005731823874033833848946,115932766634755895996858824271434210058587658033304089527456180401337355472562621714304971450655813747,10000216205084846429903465164464851869978024468510731901211659785052956578187814345924447034227698524007542900,4660951427059959950858553815936326442434525259943200751124275226489882085486282680994677448901305469402984566,10147000116508211006637108620995623757464489275815715174759043935924865930376618926464679163318403150903357560,1731605422102683928540702140865721631578381089946999430648852052635883589094394954153000546440,28559851261621995014984613944144010,119486948860726127681989871517284385442008749397658353934451748149585607930264899464516710663387721973,3307908780684068545184770797814,9112354639218328359903301359094925453152660215169081164548698687903722191190111562496341019046183,38182514090475191917433272860150386216423630915971436210520100345987296562434680265546191490450775973848133251369,233962301564954213651421260540050714925,16822010255855587104959416944551909294763528662901312570311032361796316050014479497019353253130697,9112354639218328359903301359094925453152660233129474964125015273695260263557087759672804670288336,9112354639218874772585426806109213498462927201761615468676657939304133138728067106358662747238889,5094413497779680188364247200110222045095083780981343215061063010421094347176908948381677554075055284677296764022715167231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 297072780762645875093908887151913230138854389575379452872610215746624352044989007570487215191899988409545403377649494603726539600943336775737814500894505858350551998801111972972729073079920035311029476848103566580268831582980472662522408321737672459246294873206781869708307626863945746866895003107064625940650572538287397825694867049184786555025124285982959535269376961477280480799746431478938809774944977343618292414391905325011187937018101921073202802422384238906806430739292277602804678592928198348665711679678927855413875544390398913833479075803880735802052250899063447266982528756747931398130758312189725721164892860003002236379066103481700475498589003791872511108016953993843043105602307956432018159984649164168727955676474814609687461526892132010072983548520689132226421527575207257031242707861635235532600543412505213226429110691861245519127628216102557594567140240056237522016844250341312398316994260596742506633755160935763201059343890352161614410814826984781491964449729185555661942067103559823911586196479232891528221285358643048540433090456890104543163638839533102384467657938549497679052116144941124716186314523733580596522345289593576379814387669254023566876169655011485968830089397089270461639124159007346421947504017978152077415364538881717352613521156330594853336629676758818795814784602093932983222191722141648653646075696246713650835797349059345642660011148269062344239868275048606785988011611431856429008403395696740803346046616799692981577110223204952214567921866675641424466575785077431359314960101135147801476237057118139883579137782083880966301988653945120743902828751966767206575138072628487329693695695222874923891302942940800367043888512703848741738611431323198951634509913840136432061992237410002863830849081344412249679641259934751156026483118286415366622164835321082445477891926982504659815283072001186444438926195768399921588218792624724628403562819276383252743922534604386272965787889451826105673149491845928311518586501692405479374796710060877642673233760052695914244539566605649671688403329591070373267760281014317041958567365317264428717945422329783219061558557720523539975473309159301929273736539798002958985488173411353262481884208016522565748542456151748283386959641777385602349432660189618393318123166992703279020828517005652379932325562386949154545637497515334233793109102002202590865235865006811925845567415701176106043998373590626723568261634858321198761600645690828322564147195251246271496476719330307903036693921406830916746651606186984515024836568304392041731514773303006250822729434722390889904731311978801932442512958905929839995615025039365136525868020018955720313494548587260575354146323285765269899998224162846032151562737907662556009089254067176977716594448331811699188806938157899178292599507930936951977630245877175002292091704681340760954875943390904495100145215927054791347353787301755346936510544623173938117563521578911425840527868918378744042646966878086083428058)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [69453588531314729911961463331227398551024872933281840923932204456186833646632795421145247407048602131,131005322204236899954514234178636820868337034136786703419965082450004507131424658639744780822617513824864953920972346572025626116739129520694,238297292897617626212221210478013419321245299464474925880431478506850503960238094000466802409718149010202428979580754697113416251,33999951886831633572201980812603896105277552433298840002443284117222269499097474151063,287048352691984287201277898198204297366331853969102952554817365305716900128085636532703831188407274695100918449989052838449361690,8478221256264005116227040812168408220841410073111333091645461868123073346502454968094790571373365,38182514090475191917433272860150386216425066533134752991203757892983984983407860152040923493630493439855259923254,38182514090475191917535129632624566845741868319189912965581826483319938680225139222966297653631702789492182201143,4660951427059959950870987503960255369406576907307201992303384141826945566188740913154760251376092263152202552,38182514090475191917535129632624566845741868319189913367414417262682924452650596517994568071934050539010141565754,312791155429172772188447781950460451600317385270803775242774533396880598269557833605183033300722596311804700958765883,38182514090475191917433272860150386216425066533134752991203757892983984983407860152040917447673157735808260748092,4660951427059959950858553815936326442434700504533050902246552477170896604419661365273415507606949365219963709,38182514090475191917433272860150386216425066533134752991203757892983984983407860152040923493630493444254380176190,38182514090475191917433272860150386216425066533134752991203757894080245059444670090585635543638341131381439050559,38182514090475191917433274352363032813358760652564393588742502513818379776985094218436408514961212326855466660672,38182514090475191917535129632624566845741316152509059016747010642493445355957142063564649122435840978310679081793,568963797548923816219388460665158763411847617921616664056965736175413385625072068982694065480817877037890,568963797248530267440306091792023360523263782630052986375973562562333875381257824506632212108709455835971,38182514090475191917535141568807214325802577299240583946657698653513454543250890496861034266557762319297940665156,2384782972571265371700979696971614084052658713005438466831903770604395605885581738058554485770456674823731069129448126994726969783109,568963797248530267440245383390950999717224797522229838619313917696116115320464371236753415530550709564230,69453588531314729912139329027215698207668038280904452041001806136900344665314581816069188062200050503,4660951427059959950858553815936326442434700504533050902246552111795487271694094123156309519871709660563223368,568963797248530267440245383389141306489797549445636390910717966900749630888259539997393170131481356514121,38182514090475191917531055560671897873569331427813095213743135747563100794274664801882213370300080391809205908298,38182514090475191917433272860150386216424735249310107044141961024702595686186142498810259315075845649687633834827,38182514090475191917433272860150386216425066533134752991547093771762673351800355936059287056143459731187668464460,4660951427059959950858553815936326442434700504533050902288467249029283856810886552689079043202483328125088589,371894615992563372757800874218463071845429301491896399201711443796233479837053420641645798864806312990763578793505614,4660951427059959950858553815936326442434700504533050902246551015535411234884155578444260250055928262611284815,30411136949496711335137865098244914555394760960713099289207905809529399241567567113137896072006289009311714186437197698282320,171958756270286598672819281222768497138282772047188631337476393286668732638405058297446994044193111668217977975910554407379514193,171958756229932787312570599155003860389792148403716478162182671775361620085187557843908605804241464965147108547981746098669728594,4660951427059959950870988961036035095311970005203552218864836959945484103654174073259531480227262176474280787,15991860620634387201478788351884377547404423112400720632319956352435153538599481465991339993021702221905892870279929310203065569015608148,4660951427059959950870987503982491070036781756897475891488653201216672418018734132330285756097819139306009429,610769278558225062052054149498532326270067796449336242108112853283185634722723812625751681523097793721207254629331798,15991860620634387201478788351884377547404423112400720632319956352435153538599883200502404741036608060917461358776689640398193007052043095,1952185577370334541833242288455854696650831382054260755235413428567936264282306630164048286916688506523839010424173058812494288630616,38182514090475191917433272860150386216425066533134752991203757892983984983407860152040923493630493439854991487833,287039593730681952858940565344517113650965793738789178113356175034342383095651563241129262401375024548262862962060053550574187354,4660951427059959950858553937382787646920424621237653006390152676032194885961211275723751340576435974315291483,38182514090475191917535129632624566845741868319189912965557306554666084458491405670531892706693802963537244566364,20991059110099217201241528217163557176488299365688951718389567527941963749010876481589636057862561043410287174826822421558109,568963797248530267440245383390950999717224797522229880524950543421740792482764776084545668034453584327518,568963797248530267440306091792023360455860622341738370724970823494180773006062115129977540637817256915807,4660951429520783902469230269791216290500060535605362839205029350684804595217222749482450881200158958728360802,2532101009275178184628188399376766239810388658974914580091606139036780299555749974143207841139102504199289829587230503783,16588297033276210585299831357412737734817968828017376216589717782241520334791279183620302694364008,8000285416589578748157597417760610571973421707721284373551542916900645173400255390867054967899398103864816490,612000140148186448602440799123054408110404657519194260554514795273336879518440729884195956211180364727757511210414961,4660951427059959950858553815936326442434525258296892675782987287185068768337365081623270152506298636467024756,38182514090475191917433272860150386216425066533134752991203757892983984983407195538043031035694041547319967593334,312791155429172772187613371270351963884954145039453383064114269338326521705281580018927904401091239046220114022216570,612000591251880307485375291923410394634255435416883137813309467704729379167409482847510238947037632218785045396173734,74707103424297147272659457874421577876424891509441313732505446365909729293746808112658851755362901597059931026354,9119519460974340252360333381942069450531235856782144813559850839850910535336144965635264117773522367007536052,2867199068653181418867252290452689329498940709829130244900759838661078116202843045059703188259799802728418122078236971154079605699519,41070664446242025299314232454648446589696577719597113562602487956886441161653576127491622854743895271599453588099107523769300,5013508843535091551908874443425337189376057282689809826551669186089961194954567030163884329746274879313689975822259172316,5013508843535403478920194391436577952843820526935106664966631159461692939462908455537838516685897996631970867437916763133,1408686131035609393664578348277791624313177279723306127171972007174759703515174916882096136695608961379266400570292028053044926198783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5068070084047554871471615067904753682963063183916439384969880489730667356161352155373952180377665966861650126591547628270059160476880676738055400508127331209400143875589216192630615219847476095610324804854069827304290091702141475923426245573904861577963627184482423016530803942182792896767257807502871825295447365962706093723777994999090880145923996588860731538899127877805097970685761889017798535911506119132880670144951469056719705929522158310063297043675808703278538695702782554901401323118192170096743523275404596639855261127414436508994940536164160091811507799270777092752341467138303727617543630110625440698336884798291033741494678750707602622133717297902246014746818356450015172144111765626111567632867877971191720969873610172042645858530196121781568658340056917795011991901125835151514321037992660392313632182475594236141938690246377295100838906678985478896452732161526489787589516206182092506365087930260298370222993276205538236949840288629872658702677090502150412877538541530610752372732912180882472823374882076098358593743765864956341686027614650265640667247632732892051135537304045262850460889360989194758999247218342500790473444835993187918131431076990959243352410920894892901963301565003367396240413288918364287733190307505980838649683705374867702303253661718298981543368783619327270632463922255333978725376479456913617467396737515323199750032456716120562580185740599647668458859098651152002731532793105636067156578133862019916931475975863881428553966574530251578015099668683613850431331462349696650281229170376371400375558643402534469099683725130529433294977930632773458512746473780517299261943261219131983040391094272338549598433123937236325747563123640730283495960248827795755777121832801173200245136545134734785024049264686102940642859519520557126078071253433460901201186358063357177864952027978504345676091258846589697640524660093242308226092946525159523124117507103102676972177570784855197295534520188543358283857301699795734008948185168527405564891724301847560112246862753740740063767267868692457067735590568426129179104404998066054883774436194894227856984511041355093207505101245069424701073056955428008766528839916291360269328186105675779598341833306715058713485373006525054931162938060797461439260357412157698506338198858551983827881032622746591330712530024672320340082795264702502691325190637972079191155057592622277701927695620364844305957378900879894770477173972055438795893355965219134272960790590020303076241274484556452088336423088244176554212575335502957275541726825519669309351578186099085102191486001382522389213538103639056765782563411522582696791372288491317935086927050182551032386951791796706963631796648972050840110157667430940824895573081090062828737180846179951804411166072969619863954200901471002735161757058233465274528074156110942689964924208115030663259140744068496898021221763986646472880638984156247522287528457179760101973532464605340596298372369143438165968598935351971920865574922702820463799139007775758981851062369174173082196651996735373019170699027714973561421649116196586349004247944652)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [362233777308136082735086428895001851035,38182514090475191917433273855039796399048769047616722756174733379628529343238339370955960783968040559869044045016,69453588531314729911961465140920693373207120855808689043405369376862352341746777068873875742672401643,2024940095818055865269272135093793683381607183034346418364691117646472314229140432896980530412,69453588531314729912154150414417164854654157291340684003011757926332823524417328224804361060906808557,568963797248530267438788322434422320180715896146953735950558667699432761869306296082687146172978905068782,38182514090475191917531055560611189470686725227666007075959284357226794591487202015633689812837781235218849576177,568963797248530267438788307609414848929995759069493952555408855281054409952242698444825888583963998532865,4660951427059959950876459577344945630429645273006063472685399866177927357846088211488344758872803996181050626,29857420399141067405472844320519428,4660951427059959950858553815936326442434525259943200751124275226489882085486850588463579695673160599007769863,2057531178316201702343653491457726968664147297619901018262949990232544470967634053855264748811,4660951427059959950858553815936326442434700504533050902246558688731277561217455546547715143193394172395631894,9266684129003307663890950638389699291580360786311410207594767731282452527425284702515300300975107522095592728,138084353938748056648536772002253719271754484485084883055055277917801230409961964075929383494507148570,1219687656184691652853629874915757802435896,38182514090475191917433272860150386216425066533136399299818636387627260171455020909713109804700847701506039854471,8478221264719350112138313842105232761877641307675709880386430710258287577562821869025292026230174,116206072773551609795646028293901074485106587705554349064524694725937654082171558024037909270383146401,1731605422102683928540702140865721631578381089946999430648852052635883589094394954153000547747,69453588567983864284593339664410980425305309935384853484344186826506027913797566258467121303774148004,7798464258163792063293010432487760757471665407627981145810929765166715154012161746145263485507098465934620095,1957676762805525223649672984604172098486514360898285296788381209955418502167901323724973619630817689553149892258139385384991958611424,63885019202877784582496341464821993054966753265200339836540503211224936462657228083140269221723106277567248840174,951960969014134773351197562559541108089802906204587542213248262349438576311326303950243688409092981896695,35121160727128585454944614479740795222609615202462400989901672409945510919129804871296553320212866660154113452355519644808703]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1707801052578144972353678306048858870180549364910537646381805669108717430058351666530709010787450488751648824215519042791812468574055023233326233108989904322096263578506652364346336050685343396347662679711494544646579256211657930095425034295494490098547528689522510198430877656114416775838155239893725340275177110409167877839177072852256271339747106679446877786819722372966296575232572134586845996817491282070897008308073020795557978157622370491604091912087915073031743934475903363694563800822300243706260512624899424043034332424396145502958061811446561773350218852437001299637083030564026675756618759142840720501769537322321623492372057041480184276708904840020916405855105827816175866338690266978595332716179468405667220545576075744039977770399316724255272919837622798210853814145886559354315071385061185527327881650475906448048579184790524862903045903049913798729842162532039550057210583477066865563001263488046923659328825057424267442394557997012220401275566958408946897484814474388627870392417269519334919317778462713139804543970671174893894566218485941446025213202923899306729197966529185243778933695159284303932717407311868232693079840328577446243542840532919857444443181560767084539436427389535778912392312880744022507621979291077195106388795313209688915233919268915823666469946634062896615242896358679895563140586228441004766581263688884317074232275413008461870319531946009665214398449185394254582015645946079942406542772648820206567661533612158746268408487240804301157764010089381315602372175422224464527569871133702578906528421464633905209213028902562121511856988415063741594447932361856324424727734437220720470533411624599782040234430925860920851062693144506623310846915086042866912419839083608090119618825553337742336446074393337637474917934437436756075019647114282811358271487018089090113046783894236338557220226290823249421656288377122561670486205740284870739104703951816673236336196832649874962368354947062282523593203766336307543836892851362137227052084889940111352565506057601144663099428707081789881662744103480163989775101519607571218221362190537221531515771748300075813042402492920189938809899418368170721165349422872867019163468557376198095677761610592831103699976851778582296938119309115022789118758935451585054598756844341139720406208433717427564061229513448662102193463189883876030309692404600548234509001389283230290185796016730705920602346422068016359501701268997677072470958263020154342112150483626355724740159874545994044978352781227360390664421783624032273557687202358362110479634684105540211868629027132154725027910288151326710221322608347642147334054297383436007653653082190567655305332081253993760677084807397274413887450927124425400701943454921305083836334644995366928661834935754063284013254743856484207335868526499953982573153572968718806665290087582627209176665670510404842733734010578526045015694408079885574709329808672676536151093976969513460894608100725549)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [14185323849531036218273603358261899770644350442358665797300881757881904987457088412663197703714450,4660951429520984187924476686548940441714462369755212787748853776179444401360420277457654321703024097195308691,568963797548948263137903085624974336265668253326936211232162432789432984847200591697276761874077476566676,529502640778161448676728629291986547815198367964968833064781713677679007918562515182450741998393521164308685552465557,69453588567983864284593339664410980425305309935384853484344186826506027913797566258467121303774148246,38182514110634261729027946306312291331837757121818754914305517376947264517048148830554572381601288704520779576983,568963797548936040922045078708456725591537797057969902421800437171929168004504465409478181853840376182424,38182514090475191917433272860150386216423630915968141384927575880402902945042554161160829738119707304185322124954,568963797248530267438788322434422320113312736863318700910746780364554623841853630779795696693166414608027,568963797248530267438788307609415401096699652693430107132529752057192293247328783243556836996838718551709,69453588531314729911961463331227465954186969102237147905903187952223939599744157780242559102460475047,69453588567983864284593317952510797929597978280425735349212644292721843588562755735426692188500768424,568963797248530267440245383390950999717216569597291882737240052195239335091263922828930202144301817902762,291121134793357533458217373533487183531,20743102602784733345802128774183149314144831444262066655855871661427588381092763459632303712371443559273226198647538135971501,19262901058287587892453432875403474319749714325196547854363096482573499649785198753187908385746047083344471633152111939602452595098105527,291111202706453292443967248165480234865631264892414976176083686378599613762121066959242550230499986966514668443370627519746258617,4660951428153752199479850063417531955473422317471884926292201564643626502963833241876602477177601103040198330,3046560694211079149631904761597649484557756837820179685093811956045882759355569064338251116211508210686691672476904175322,69453588567983864284593317952289888111797804922057379448194882794636434818367334032104815910895859420,568963797248530267440245383390950999717216569597169271119886795987824493274921239104428956520485738362632,373705850918294508549933435392451534457034250317935166071732545313117323227584776339665853751741179556000752988839714572994721546,4660951427059959950858553815936326442434700504533050902288463595185873211889691886725987189470637174217094951,8478221256264005116206234089849753321029175364874303093905854370628771449434817417445005827618681,69453588567983864284593317952289888103569879861489880021073174503014389275235201707645805845924657024,568963797782584067407610632781735324946291763366924112304486546466059848896764596902278640722859327076329,14117646546336618962276617950443500,568963797548923816219388460672396542160033413690755965278752952801044263038706311528860142066169691617261,20991059115025219564553131359805268907251145743121579020209940943378827093403605572170188619199443056049953885568590552348668,4660951429520917422030829548999714918149608591202031087340500546841267384255967359667782195625157989138282495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 167212867596729757160727750278898457946665843701224162309993981291910476403595784010304236846211311047421273548110367058947520275371435005035483186733405871937903817673072071767546493729930891131669283296039902663952401348518280813120450363897857747610428581877675125522159331323351203525832921350881333923442839358043636303557182124912280414929871484749525093306772993509786112882239562124599817673390555239355207692868332421587043029262985901426203410928515298867868883476549223237806307032873762920806170086467258150123245312684391084495516544907754553037115134804655977777772952654305585306586897628653567685136862135725200223188080009367046217326981868642493926087296322289532103191564195868276202063486746335139238603773244207748186569099848514633604849798131775916679943382126574088763661760691706070930880610745293862186242415076739981014423687572672575715245145839146766871829836519032951075440389776583281085813456839204177660730485491962716632972952182067377961759416380779996820779877539669491339261420377920450340109234043068557550909315660844006915834713334136207485078412231423942089065576750351219953777429219069648326924565183267355659034297906627984950564269330801805156251139191570159426168987934193130113599332462048717409250269265048251270705887315792675514215125277634415663013044323179760154655722191503355665570223593583780144643882083977015090283728305638935243102739638371365639273429863388705534479928643621490670044720455540591627035840407487784082771643658623200591932476156580630215966263053716900120318420869940798750290831248148680448624074096214261984722314008115229042852067861348457506035082941519091625429525541854879336620363271980590453516394649184925162262731456288380451611164801511688479923460746666602807674123354795601726202340475752031072088144456706386175225022008379260196478448916948312796079587099319481280603730449204486869746147068139866370229239811611336360604109862995463192143954757781201032854204681655342424536069546264837387439712702824075183808997362898882982297067178005290272500906288803268898813356853359563138667823981058139534292684479632987823520481817458342140750764102334530154433025967234948768201034910870410988283728390299600659899311374834449850356897253029745784896327585767184900017501449934828695117727473422800819407328875521874615828642537132185714287365628569807477927246278056468058734441791939535225539667388543982389044458500677155321299027503924094150595046943505634849390122485130343585548312884966367537142843657385068930074279580768803024870703036502520987299098370773233579135252924978269716077806629001533497711887492703785211156150607416392054337071852318877243215579114459888929083173281002813238824707723718744162873623738861845479503983465628474410307596438391469502647457687712234848240009597696769902169361046480166045808546222995101990520977576586374344119585229140820176064937799175669170219630136768682976999000946865647443540474854148073405868662306847142068056009002306031928215901)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309094361483786399490745605321986156263564352523688791244347297052239343957295163848600733170524613095399978600347676,568963797248530267438788322434422320113312735055219150001452484516849124259232939194923086022058407213290,15700944334010116699028695887540284235994642670,1723345525675856762933772138735,226112709280880690038702819123769431567456783685001286233765566308404473160561342472651598707403003627308409783091428395489278197,8478221260740217808177895257847886731392807600279526369759895039812574790085574129050387828816118,2308635767989037199684050026798533471123703,34400779250851853524535127854823679,568963797248530267440306091792023360455860622341738370724970823608517642782726299996282102703234108995840,976598161178053950532957018121030967178838119385427409149631171868227180743274457083727722381532217850113,8000292136371185354694252785034643785975034320689517055361898204767143542410124439820588598832389023974144258,4660951427059959950858553937382787646368257940382900727072111008255435710844523848993647556636723701155477763,251163473915551965618121764093960811583557348961642764362499912290534838935953239435229444,18190287310216893147123237512288256221362808742432173661640495610893208884018171857551058672924933,536890516939992132763257482713945641988291999762953923545889783774185617321811519063100318821025803345733201369872646,568963797248530267440609633806433630623191789269015823216369067746837138237080276478383556092267969231111,65538393181152750826173259904396652125233292859568664037752648712938416014674136786027289401821910602953833691400,454392566466264313608510114427641197076042168529087816642770084732119068962671712545660794439714780497966765541800202,371894615992563372757800874218463071845429301491721152965553217290757172772896614299102909553473719348598913219279117,20991059110099217201241528217163557176488299365688046650657064425703322764305121807117749731963069453753309148923552990345486,568963797548923816219388468084899173404853510156022751335050350706231451012792492005478601374075413707024,29089025011916214137234034482179372475737951594784536850638608216168274409208751709041357716030047486596976175762286978382097,150108459007688294623197482956189686398424401939924226803070477027079752503422846891014113393870223642,4595523601084369797484034439452,36835133924361464053122432776845598,568963797482186446049516638611900397077763612811405107082686399025040518238916291957039837995955732461857,312791155429172772188648030733585824311000263663013460152761582622284138702618410741874397689548890507452696829737253,568963797248530267438788322434422320180715896147297026925796612005898374672987869723957188490354848020775,309094361483786399490745641988633730284313905687035475156495911518946158956767029172156835997316955181342096881727784,312791155429172772187613371270351963884954145039439898154267144660446853181624545555124378776950674313665682186811689,568963797248530267438788322434422320113312734050784780643577633374464964779967868079833437977394926434602,3061398316179437300655585525792819631565259696223157199834216937618978397818652917891600513747608978527847045239157934492395705055532,568963797248530267438788322434422320113312736863024449792816544501556478143040869450991197226879447841069,2532101008824184603333229426471417723084105936409850167948558615067642310321945795612913255525510385493851453445197904178,148890736269138178853043160490936645942,4605864903758964861880257693198603764257421292071160268235239318993644259807178352804667819745891175222065466,38182514090475191917535129632563858442859703857782132136407364905116352577180851400129438375034584054011453880637,568963797548923816219388675584323086675457606434968986668550888701536786875054062943299220339428149016894,14117814950912217099752876686817603,119486948860726127681989871517284385442008749397658358684332069475020092092240605792436524545168488774,164842446229797004764415489210270005576,90623450045862819841534320634228716153681841764682,3268310416200407090720854358347,38182514090475191917433274352363032808835411162565633924933267970127628616283285614009469748492976929762147678541,2057531178316201702343764013759088952540340040122126762633545856957622815304138806256912677198,18418250380649432011517205115320657,568963797248530267438788307609414848929995759069444840856160350159092031611160929515966833971965424941394,2218542100655772350016682834262,568963797248530267438788307609414848930017151432257190219298214457545265865885534442187547142803494648156,433460250674429746526986874374439902242093557041653048100422431255482852989297473750204311102377189574779900537190756,2057531178316201702343764013762380765467289577204677516721192304338206037442583170913159723366,2562385145275783349771046073722990692727459723732226591617437678393393310670508718443801874285441148882680140045540768104,244591987909753947908883960213991242089,4337685633254533444459864581259405615480263799360051276306920871553329961948930540225675842360429829549751065636950358378,529528192976528392213431561153189971675038079735471538692179041274451244576899533036610885626788101404100246915627372,281815159470446387807052081534344640878,11539956785443712152900225829091668986373548275492826227581957520546618378738431520304118920440996734228092328098387481712209049063373168,36602664190497865644402,454392566466264313608510114427641197076042168529087816642971417881265662631345621426145812301366182207099798609312127,309096916734810194710809041407447778862849647043486602638442038800531979142658166582085310202106095319363331521886598,11062432868255598317423540472862642655735331208,568963797248530267438788322434422320113312735055219150001453064450559161340869951310510884248856656198027,14185323849530489805591477911247611725334083455766131493123921845644878901180406925330701353073036,7780109544806457206649270233547169205267491948363375057676919252491220401142425802194939611910833293379090837,529528192976528392213431561149708223338121510551518886296305834168068552900946906274264850844388302491444989093067158,19310735824332876508031026382453143,2562385147831089426493943112513145791840367815971224307904270758710000704947785683658022233037376976248722860809648191898,10348711020580945146616920035638465188976671134,9991681280132123353811588413341994522441169311,291121296498029971516866750780102523299,291121297052634362819298826292182235556,207379932694181875549610112120989170085,1513742801025747331465130811000164731533734,60669120781149981170811736658143068284333162174370542426110376,751371884492656922194650358681066602851423615590873513,291121297052634362671688844905486858666,33999951886831633801364819497644424054291312252625412831214020336162893517670870956459,2384865665699124219850670960295228903111084,4605902982427318808788520406790413571913125480029933571820296263986401587681804240442924234547419068665805230,49820768543287039850967710629465592520780100058770525731961264,349998812094253525766345586258000929987223224016913223436357841598581822237296034387442352011963536671998403846703956851110820273,16764126765199874317059392208263233330827644542109262302093688084748311392139300338324827358957632673517835412543236729652167219454523833,27098715587429993627686842544929210,38182514090475191917433274352363032813358760652569329298822832385096450602691038739062078844089381785792407517627,1366739493912959200918331354512701078059453,113764010144468905954857387216138177205932086521909692063528614466879302912060134876950893048740344908536596225614429865203695323372258618310244455004608,11738539834970197887811138013910282786314960786302645445432134092810209687326033587803220653224355292318429002699432825526665475656358210563024730565,341476526918016977441634108124614912779216700578873529297069173667761405487369370167288725105979351097943402568518139555985872,572973842699070303906724918580160522109908416699202963495147833912850954456943484629063111313528423033927106673145,4628331838726991840675543550,620540975470311917693695125196875397347730214110829614840751162085485344718768210691255298039885372584922309573119]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 64901048633710627702988340493057525834905276787226553107644370215898416518018557114706759931592660735242672036186568155288245279761495809488781001401643117231922215060256434552292439534873043497672024698907297810406458008727633604419998852482220104031857770730033981081915203493874105151234096055017554265598778703664793000186784620906331028258087507460866650193043981867181364957997118380985361069693630162389098367046890384413141692888969181424187625499958935363691088179780412410444959254864528988117521602262354199096989527945659055395715186035981817039713842358463635080705412794694400307730684854157487818183193826861485576303563140011655495919420912713296474570849500201085689108797537458763764482559877007432610195720461355011789127298234090873078928324543246547894298955979320314682073053162913984920296341119730660143985834000031169862785920699463062654380688390006795841138125699317831407353247462548028774633545012700856860622794345033854963318188897524082761501032246932651659912862474573805964246008567769915096676972309544583237428801079109294469362710134235979910484879369663152441374314494889301571908681827853180922426700079789264677201469920242349132348889616592297311628493314661226437609522751009896304178305222973652741223034241908118790271049456322470456472036232751476842816805498018007053356363353410978489358391516849289745722917656281521897824636894467532163001474409357759642768909608649522960589246992812628935382493497228647410806327527484851032340014743897447507033992631882245300924884193896411021773503618854676443776013850610688016638670734552293638163896823708552454884407527743538589826771411227044411378254527596687412877222309886667117260881980012251691550669161506386562207800064227664914699009091556342068198800397061693032776294348454890134377113688606143909798236104460938783799007275465216638283251852642229272267820658415588098726423968478959558447938630626854394027144181131427232975708500475327495814084037814586163719381399358704459508831637936187281235934229912615880462372672446405049257096295585256651652827514880898493325024845967285433263958225145007468489813014250128088096434262224841351076862536102491001559827793397033805289523606176589322670956040454861444488439184807504894003126546094511025074824396982570719442032600009581707135386522980478813515510543290328199064942537950430686145222183534580306477871568100776609139258339898119646691958795098297148153300708502863859249255334092399494859577791708877184579583655182026112246780655413686741780321233817453849119974811559986326137323935050896608123207900823647532504280120936173229179598814077198502364818716133973560060174407866407566043376681755224339887555374982687344058712030514908890373837739214042778662656039534170429222728232321627778055119915812600623413568930086121283330378881951382268366822904415588198250815132824903026463044785159282415285850956288636347061935045878730692384494846984705767038570482251299358303349976791431489147422900377903788714283667276911346554938567906750201919405567931844551119086374223248669818530167487984499327287282521853446309385426661606401493681062364264528264635253203054165557743376589587666908609054001262035367001233179604811528798283979703128223138286250061797153704964587698128052953067586425964373532088216537792616127577319576048269297678719172509870)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6477409055353744496187231446334020635071956268629585889339216272770911853626679459278836862364722385893046805,10544838488456630353630295268157437209603098482901525248545,1034939118196289687036893715429714300498736991484192694348668700451034668340772834468744510412,568963797248530267438788307609414848929995759069444840856525636349105091720485341216573320441198788328398,14385560409445600936850561147880365989597260804613087904121211208737968590032475822724715905137620,115656872318617111779566037853485317077,148883840111212770781548192535361797080,4660951431708034627252242194141482816435310347474232626618695745847738767721966201703466455175522859979226109,164838308162667462886035915176012069886,9048524217536632943608617113703885947246981928380306635775]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 21381912479471054136591413127248088720478844924607746293178932769884489167651287556664241690326252644440768428626293473785988051878336240325755792154926969204612130305677638749536555330039899871530265408874239229150241063958308741208322637478062342324336386048521685885549449137870086094510386952789801224370038852711289378058182028078246573451781265317807929477871257853198785141228576353961369839993910597849004719556864998805168243398462937236884149721899076155633665804912701157897888979127137260944066440106336763150961029767652213984473560316289467986349880535306267686413151033498624801271213714525131497187978994831548379771284497471843171166461118845436373717113385924283433778494077476409467755872816919162161714388941694610556679774150014783418727040814605598544610254757498808553438570977151882873953994170052108927434051489865591773532092354154289836720827180278191052119614863938103129324490421339305439970095951993870146285965358268215464696377055456409511378607056461260923409255331510300432893360292949701705022546593434530768183939415431588716237388746579941399591060378583632460197355497781445083958265803561825612277808200090965201175343917325457417780933875270941372777051998651879305325957353592959458969683414364799697150650331385841605310118304509151387884440469479992899332960356925386466999668930296783267545584793289063321876704255083570479581906616028073279289288171422846162936288442905066721744243138787142480930605072964792047590241787445285856352485974340377470470874959199719283314031746330520162459935356505676614981886918305671355199618622566122042921819819133664120170322428875313005372631343750042625933146338161945433256518146701304652172523611014653814024275310553314814090484757583735906649999637473951967197431569626918233846595376333178839259438912531890567101819536540574315712529069783687897080189279232634106046311508180661488441943259502472571593679385620556820768153394926090307175226649191013045881738655060605758102913937850873326361573240612546028758212560062741633219589508454848444384070873459850473062831228197483020099110191495811361783030427837150755241721258105863337441253675389603258019700238421637409753205070203085214524462996601342227849412441384686839163580500903271335626139352454969460492323166760103372078986046204749574578262908676764929828889563150067861435366148266284320812160502796492021090495777360122507682580772007532382974685865320733780924144498795044159617808037793360478843274327005364374649258107727065143700731693066875442587255986003498903983868031645143951368492474236875773728773047037605870767756627960382656632352752480632842495090743437483173481952801307862094171841591130627787735797409920552130925669597148262387692280811260262208035767237454814918925415717715287631062964396451566966624224929519739994620)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1034939118196289687036893715429714300498736991484192623556644100937985109229816418058153082262,4660951427059959950858553815936326442434525258296892479596619659108670224121118680060914528154785765593824678,1408686132440464293250421648710261968746045622934332826408359239912999330740747166230159576222468898281171320075072548976625132355011,4660951431708034627252242194141482816435310347474232626618695746650565594869068565474110113009581674519969276,3722383904491637257080914857391236686446937432829711565081623800168778944462263999150171991586168072441399121787259829759]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 750512425485129107560327327385524614218190545778920211429470714352635531028825283308501852442296675729162226769943484550433353173498203624828257962428045648556119105708120233592184677568231512281096992659545998821741717459614617190451716131245228985302347294974600179016454345954191316454253034250816849036591741785095951590082254736913192880106006784405731088107294218603745826397032607711157490568887375967708797929126838321741643379555884497254878116870143025139225710046001816764940226356375595038411990029633073031851508109004176156783419167144690266024191502991796276890135603096930894599776152519782106984944988781029642432948347710048645478076343141519086535198118973705310128673505466309712258386436123886384458878350351847579590136533135886697039601124853424146367113322186628181199636916622023031018652392266499915174222939750270598182111263928152271408046536522767075771388296215059766201055988897803447350636523954974961136959497821314454957008957784299308295556313652405926237497625473923296886999024466154609760792231940504368925909137128134678337696233423168175487051391625316321666353294976322147502378912586177638716705478174475707941867682704313653902888480462477030896915252159946533582090169889426396758573787683780060513795240014052091654261143211383634548040203278102883417185190000018800560505949194097039703858021598439159909214070318931613219251492792519779226219593381219011924992537043133103476487018087797632176980449827283762637092061231350004298561179629362084915931613217311037231166607229159201163971012260903937556273034021718291071452468949392545551983740180991233818867444143549963955891324173121338522029776735851933462748596644873614370402452891174198622868649430733435501784548536365881200924902319784551621159503814865977739362931598520120339709045888691389857462302934711582628603773047940184852749815661471215900897843897510040558934880031195111100691133620018243740157887417122628993400525612339346244335705496021610149937400956372829100732874546484359601681447295529581089931677677493377786233179158380924203109874982671321078460991442892026462884669869715448659193453176262060660516922370453263367262344754555057764393024387756185141273539318923271468560432677717668566222742954760489186998898867978917192538766330792223654229741227674024301855514409487693688131828901439266350629586447007609646715475710900129158895171170275065224228295079130022949484619074556130433747629233593638853360221915918087023849998259047329916315279489629859019267170698129517886869781594712359495553768940345591542994085326317869555175324101816760402494621902607744479983611917060997710593068788228586079474514451162098745860976846895879262046289938860563866530137492391760477680861666638915898922630288655198272623410803260936264689173663577446226125844)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126335341576695518437120814871791296447599730405785232367510988217302264383746950683541393]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 402 s23 15872 (Replay.Compact.unpack 402 15872 7568983290615741760870160938790319324318207593656132211328794972926241167313894611639372310922506980244330143176105827224129369287188804342480739535353391324188255477246216824565664321382795588843014272955381470611522731436401529887305582004973012671064240129521683026120450208795092224347402594512445832802637708565300566869179148213778550425705066332679687588845513996410382288685679957664044773222802666651094582065553762178870342842131961453828587142611401592267075820062650571783340346645507742204233313149552159446646500482619654746634196076541513642774141215168251142916017518211073884889968844560222182162466677991488346521914532775823003019114629002906134057245014600287557234688431083270222663877023331727172809619904417329380112912763027098234430295274047003472102890469544640044959940941798831996848565858657269114353936862396911522172595362875056865122957261783343002000547828184372408530260216075509956011446375558315119943747888507048683967405926235755048123962543410439926731156331695469054702643327468063315478516181765935380422300835004070348503231635964977983006232592022481761755641276016489421137790017416852553162016097173731963404665535891767627104346190853408208136736424647247173536899858859393125390962361037309352079432141910335281502972040690268373602283863042079734430631099153220118591276474049592432552389019562138080187488846975016489512995424115418777858472646366246333395644435128092674783805195325190520267843550001877482002893312661752751352461930664293198132525130151822473156437136398402234556494778886064898122701609386435793440226104258667360932668276570719824874828307398330842190811139200889750754984440609616171067333123695263187885585776349626876779864837241827814788238727433361819662404186635579653267310498394839052719728783794514026374257405894700534807352057869057856028505504914402742981219966835416060445489035023123890320177508296426771281990146733572279528334753062373754392519374116627163164311283671534408542853368022324463236530138994808798404006342028264376561814702783905450700852380850654026354973907673291973970682053803699783253026142058474434512933851575070204863278107266095542383951984381243166461712483474643117622146809681)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566532242381046757811157805746740493591450860815080135699005334837591801864 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16273
  rw [show get s24 16273 = 32566532242381046757811157805746740493591450860815080135699005334837591801864 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566532242381046757811157805746740493591450860815080135699005334837591801864)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566532242381046757811157805746740493591450860815080135699005334837591801864 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566532242381046757811157805746740493591450860815080135699005334837591801864 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=232 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = false := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127
