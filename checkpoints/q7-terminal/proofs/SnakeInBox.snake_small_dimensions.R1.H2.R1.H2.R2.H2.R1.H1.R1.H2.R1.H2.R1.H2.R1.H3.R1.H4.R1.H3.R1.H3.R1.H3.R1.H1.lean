import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4276487))))) (.fork (.fork (.fork (leaf 4342023) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 31338833059849))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 48934106112023)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233365))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258296859)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585063) (leaf 61027123585039))) (.fork (.fork (leaf 96211495673871) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4374835)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 34638307680295) (leaf 34638307581975)) (.fork (leaf 100609542250535) (.fork (leaf 35738356228151) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4325689) (leaf 34638576115739)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4342085)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205625974773244248070) (leaf 4260167))) (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356630685620125706) (leaf 4211019)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 841863304062557166928214392852)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65427854876743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))))) (.fork (.fork (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520)) (.fork (leaf 4260201) (leaf 4276585))) (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 62129856929839)) (.fork (leaf 62129856897071) (.fork (leaf 906244044492244896076461097006) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 70926084202601)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4243829) (leaf 4391285)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 137997233135739)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4325757) (leaf 4391293)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4358529) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4505989)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 4424073) (leaf 4456841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 87421711769627)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4571549)) (.fork (leaf 122606218076303) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 4571573))) (.fork (.fork (leaf 105015642841255) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (.fork (leaf 103915996946589) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 113812943986823)) (.fork (leaf 118211393151111) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 132507191877839) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4506063)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (leaf 119311441764563))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 119311441649751) (.fork (leaf 135804653068487) (leaf 135804653068375)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 4522455) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 141303956119769))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 123709890978005) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108608643271)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (.fork (leaf 4489711) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074417)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344051) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310421687) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578824415)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 98416021889041)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 138000454344751)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 105564793733166) (.fork (leaf 109962840309806) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565196386356)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2465939) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2793619) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3743891))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 18321965080) (leaf 19932577816))))) (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (leaf 22348496920))) (.fork (.fork (leaf 24764416024) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327818776) (leaf 31072649240)) (.fork (leaf 32280608792) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3596451) (leaf 3940387)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4137123) (leaf 4186275)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22885498920) (leaf 24764547112)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 19932807220)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 62 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 24764645428))) (.fork (.fork (leaf 26912129076) (leaf 31072878644)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 34294104116))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19932905536) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 24764743744) (leaf 25570050112)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3743939) (leaf 3793091))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155))))) (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29462429768)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 19933020238))))) (.fork (.fork (.fork (leaf 20201455694) (leaf 20335673422)) (.fork (leaf 20738326606) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 22885810254) (.fork (leaf 23020027982) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 21 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 41 0 (by decide)),⟨(endpointC h 38 0 42 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 29462478926))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 32281116758)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 22886088816)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 29462757488)))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4276487))))) (.fork (.fork (.fork (leaf 4342023) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 31338833059849))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 4342037) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 48934106112023)))))) (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233365))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258296859)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 4227361) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95111044505637) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585063) (leaf 61027123585039))) (.fork (.fork (leaf 96211495673871) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 757673105447744466510940487698)) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4374835)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 34638307680295) (leaf 34638307581975)) (.fork (leaf 100609542250535) (.fork (leaf 35738356228151) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4325689) (leaf 34638576115739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (leaf 35738356228129))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4342085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205625974773244248070) (leaf 4260167))) (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356630685620125706) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 62127843418185)))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 841863304062557166928214392852)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112))))) (.fork (.fork (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520)) (.fork (leaf 4260201) (leaf 4276585))) (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 61030076801067) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 62129856929839)) (.fork (leaf 62129856897071) (.fork (leaf 906244044492244896076461097006) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 70926084202601)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4243829) (leaf 4391285)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4325757) (leaf 4391293)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 950815326183454877938036244544)) (.fork (leaf 4358529) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4505989)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 4424073) (leaf 4456841))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4538767)) (.fork (leaf 4571535) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 87421711769627)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4571549)) (.fork (leaf 122606218076303) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (leaf 4571573))) (.fork (.fork (leaf 105015642841255) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 101717107974313))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (.fork (leaf 103915996946589) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 113812943986823)) (.fork (leaf 118211393151111) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 122609439662223)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 132507191877839) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (leaf 119311441764563))) (.fork (.fork (leaf 123709890961621) (leaf 136905641107669)) (.fork (leaf 119311441649751) (.fork (leaf 135804653068487) (leaf 135804653068375)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767))) (.fork (.fork (leaf 4522455) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 141303956119769))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 123709890978005) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4587997)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108608643271)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1223157303181730225354450518126) (.fork (leaf 4489711) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074417)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 135805995344051) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310421687) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204310388927) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263))))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (leaf 2089087))) (.fork (.fork (leaf 2105473) (leaf 98416021889041)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 138000454344751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 105564793733166) (.fork (leaf 109962840309806) (leaf 113261375242286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565196386356)) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20737818640)))))) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 32280543248) (leaf 33354285072))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2465939) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2793619) (leaf 3022995)) (.fork (leaf 3121299) (.fork (leaf 3285139) (leaf 3481747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3743891))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 18321965080) (leaf 19932577816))))) (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 22080061464) (leaf 22348496920))) (.fork (.fork (leaf 24764416024) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592)))))) (.fork (.fork (.fork (.fork (leaf 29327818776) (leaf 31072649240)) (.fork (leaf 32280608792) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3596451) (leaf 3940387)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4137123) (leaf 4186275)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22885498920) (leaf 24764547112)))))) (.fork (.fork (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 19932807220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22348726324) (leaf 24764645428))) (.fork (.fork (leaf 26912129076) (leaf 31072878644)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 34294104116))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19932905536) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 24764743744) (leaf 25570050112)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3285059) (leaf 3285187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3743939) (leaf 3793091))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155))))) (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 29462429768)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34294267976)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 19933020238))))) (.fork (.fork (.fork (leaf 20201455694) (leaf 20335673422)) (.fork (leaf 20738326606) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 22885810254) (.fork (leaf 23020027982) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 29462478926))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 24764907604))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 32281116758)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 22886088816)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 29462757488)))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,329669314667782341886561420658827857924,1862084285640941804983915515912,19959713518988996835090832587165707,26611551472501694385986224773140498,2535586541190792238241093783571,186104251986539797038821883895200616468,43974660955555465882030788471492629,204715715923834479875035254791665913880,26611551468874179003327384360587289,180786690887054981592196098807461842970,22717804197570936019325552790081564,2795589178279578608743152335584827031729545696354209435680,43567507215594198805125342282715170,42512821916204311943080085215842339,38944762048520955777485351886524454,1851276983629407728684592083897777163898920,32886730854116157514563312765433374896712696565804,4496476306026850073976747790381,329669314529127012267222960764056244270,20771524945437478772865064742883377,43567269502090665129625028923592755,252573765581478272060221599536183152693,745385210328604298189024019098255156303641105150513213,4753999269073820604872522731584,139864739905,145237708866,281815159004971260743622292214492958789,3644650234838908665822849798214,319035490701483669729178003869753413703,147387617352,42269670743487100654289191162679370,29856974738307892383682901658996811,2308629782568823610469485178274284269998156,2951377208353343733151826251854,129667010640,139865002065,149533528146,133428187220,129667797078,146311647319,281811264772426257750606996552715341913,142013272154,25963385923326578785330459764068444,3644632100508856551023087980637,285803329829589708031888176537700601951,42918648374063510722972253082226785,3288099320137791868688260272226,24177731657999892822884622046400611,3288099321908733349556975439972,3268289863133344097525284802661,28337441763843861024871,1393966071032206892330924618769496099524713,2341300881777161219535163002824500014649450,35537218114064400260445069748408429,162180745131974368052331511499049046130,2700651025758472944737219356782598322393204,3437802979111177434407355369494521758176966154117273643705790478323911,789930173649967159846743261843397559707765810672137657591438971081,3437802979111005720074971153857623689890887296520569815241977281024211,26611640623527778859129845882032340,220668398984603230484223859161219600599,28336847139157318602968,289791906223162394432705172794662064345,20202993461656632660168403024515296,196739374274607258476056057037340283105,165507709363887598303178815305151680742,212692057483891333409445140783845380327,212692057483891333409445134186775613672,212692057483963869696491774885640048873,24015492156778941549673108508283115,127617814890256184926303713363908923636,19229546761166655046053559698624771,3624840776063483376198047174933,6106135774059211599583843028716682668431203147247078773028,24015492156778941693797094019338533,265862476112590165051119559366939250983,947461101360763281642352238234189933482289,24016036828635119678110564402598195,169496772565011004988657949508204433841,230707052368221445369025417894961547177991643658651045716579769398607929774547,127330231009112936266921909921604804415871076456580523645235650714014757888362093895324120,334986226650931676194581820187061522905,281815159004983351034998308820271501786,1039012195077267608996848586831118083787937042938773155309447069762419332013436960912821031394,329669314608361220000863099292069925347,3451292827078862987519016215959000295324749746457296462248878466830835,28162481978542656905386633211364688368497237756109161932916181474752074239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 321803525980154881163227718813318427893371046094603264078153655022093560223634107896798531100566900600061377760169813740637851489973553546596910848534382003917766534194937020083744333972166306650562054036018171286648175236207372794841674908785430375296711654698175431301262766098593009011054212083002954558772862516515036505482015510899158521950589924122240751225595527295600319445731689765810775738686669488879095435724447203903761276218994115596514628926113719897392405614054994851693518783994304882700377812130132713950681796456680311760198316901860313361367357994935541981384603365630548210844519674006299520558135717697788665264533459588143003222221846795019181266519413877454340061704542023855182870426553073722305118111789920565677553818503861006684644376042824365136690451909322934214858116939991416638431555036940274764438762812266352610296977359700244940735477618845331846204105001988112228204300987528541158285117665350561336212702939058491217088009757003953023001190502087247964619917365676682987300219733264695110339063558770207481113603416700066715915679569348315019863388173692580461299618936927554003241990559508698649267245938514010904826350092388833804568035658740795532701196646189955023249720821663357973999650297517099626091690271196498648462779677805685826776009554567660217712540942100438318638631224318757230133333423617298145647697607844393109912542870739396785806148047784613820581806754906999588466683427433959315746706644409127792777946552690694854427038860118968167493509734060761606820527467916425225055773545674709385189252884987849628044965370557729341572820748677971441901803780269268065378710160950875171563777231725224663899570359190113747873628198925647827764470162096803939086442280316333056873881450191988803307161031195832354338226550160918556257648011634218399545753180290108431520248806758721431689976799027695610919606243875115545208195493830659415323072161087512790539187972969851655856857431537580261614877063152590200577611239364940432197905227258379347376809085539976893183266456074662086425444230476281508275707191765243965762497397654330406667298181192320269617686822440731656632606705880652499620504833345777271144208233536124311461850443079428397910167708924607273933891662224540779177725750570965759720691451733222806983222233493092329837539759303769903039863296906436659526754992274017581036435941057226508432945108150696101983919933569463779752608865455316235380195156139670272228546792369715799680582452715070947969939068247822888647213786073183155278380832127599218550906702508405702931352939001530300724461860883073180584145791865642399317964962470279947188735715698127059111983519908589652442965458693211523489650359572227503360074279656417335572008354669072292772957199806794039163564906769938793963478956433704315955013546043002407153267215558375267447055527546615157255465789986123178021630500874998648330953494655456896259088973846743901870055277086509375918541122570202938851840973451063668710205835030167835750150323088391014622929359702769717575879912690389266574225701686559105974091230488793769573551650808297869087870193680299412859711794590670927214985606180603893514918)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451586,265862476172014914599720371987679810258,26936109646286007343011323707790036,2341300876828104719811334990829858818790101,43162096766047774152942870219264726,24989711368122979023220606944547544,2308641084901010426155525582032168899842919,220668398865760987745790957904384791413,43242750948432238402841872903017335,180786690857339584946068513693184037752,334986226650931677965757552016664302576,40242836255903469238386607994999797,285803329997958015855437189731939980279,4199373111202938668743448073208,34401432955729768821830085427598330,111011485870639929473801539164720793037018325267669954403238610224464981713011533742463310775697118203,112105111233031435678821404521477283742657417075650314386000359805008242287235194492340874775248344060,110464673189444176371291607843833320759922654618828320503214475723184650980090720168318730003709793277,105543359058682398448702225955846097262209386190980902392447270887133077750973694391850664104896336894,186104251986515615127724256599308768255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3089077210559019686126054375377686059163544228191583532982335691764391130262961091610804148724540595011350789765000174404772980915961647230918694919900543714843003782041533973232551290119192886771424294518691182646134843960355496453276914958756854028345210164672448272963301814310827638670934160411071176635298998026351271352717377639865870146656846464267294960713613800832804379652146801644147430887241574146099192611063712874629912541264595285384120241134886431473698834936714835740946289952770871363037493329637115430191198428706081279691435358267474176718008177224132401018172298875515140559536929377859189266791826474429925922370730137242932119706200055618943027671053765754242459138619227129314040217302092798631079148433969586263127089372794074183407835196208219012916375531745166304380137395192802374775194417758788968800878977385398538663245509812820772487025860591578759455412029661489634141277903149288717246209366323635499595409718291522182143101143727595843539200277930537341233672197931609652225639567615238167108598862277409765584614444858452117224168080387980099066535438971586534729800296494403394639248785219596587966553608827170939138624706608285611558307690997120844287807155037794671324095148255103655959983466425978635163395424805000978471965002624300242998522381325608252428373502110016118319306860424445527942706380941707216174207881999696841483773403872253335448113777390446172552613791652889282742429128955943355985929852767431686902075294918303646043201799839413188239105379541703092997048564799694800456742541373834575897739847998074192113721187835123518704580270507568041540822783835848714325021977711669858363538430372308904314295379456637320501528107243701770189488342890348310457134632846396798832167922000262236938242622497562751515042979248891410136896382600110269620171836300217341009882669587349796529154770077551226752378764773185566001648109202469488850727546124543153474131728404159100473913585020609091097135467184956760382002374134900511089790738018510889830312425524349678819413428170136109389396146478182462442528326558655093348434373855255630831936743883920174381074922003681739491067563683336439523157196377199512234790729482989437061268295496679538830187456743090686500568406964932539939341640526061038307084466389690263575736997708982352782224133367541325743941708786331667146774804462852842522961900598493974534675551188136026370263880354478872830753927985137566600206985191209657227782155553799945948704443470635603228166391161886827883104476222357314978023019895098437860272973559707468462830885011668268579143044116924763836482731504709042063354194115179335234580196379820169193476824460955722790101770342153445403698618792716299007875872792373339788078745665587400286431216017687714980868826243923636338032038130264425656052444253973334263624385226383489571219830466228900379003536489514795064761043429377094499436401631101057301492834530909816508893331334731726679615227590)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944762048520955705410162441327619,2911758290802637286683556647943,22717804197572706780649241734026251,314022167692855073746685016477933382962625095990431283208412904329425371108578464835539713856900467014659362695255055,4912455596463784758257670165521,38944752137747086612768778280244243,148459852820,334986145461866096401557601740264313878,180786691213871151963536491380830639128,34888101785837554388561591848637465,40891863459700451058728490971698203,2341300881777161219535163002771723456517149,22068687848796335998934887491474464,41657524977320113908159717963498964063937754141733,32453915510862602248077773164221479,285803329997958016003047179914728379432,42594189297145527381072347183256618,34401314102605517420796239815283757,35374632025900666463176820036080687,291384330431801869252432944,13484457176445822310948682598124184663076495925149941467677548306052813840343105489296719433798708,4912455596463820795857493038133,212692057454238801643915383324452230201,2177964678688214697677821434996383518561338,44542568424457712653901311507502140,111667484381026326074902016743526929473,41945152189828673927506035142104143,38133366589275718217158620500137043,334986226591504507170974256626002564180,30830530399281991810323858977592409,4199313873395037688543783949404,150108592576136266407791958833367632581280213345430105784622346992735870109660978827529745086741058654,4679294934583650541409422636619432984773076621539603707172008880086409915764084224626763327180570613162021985,26611551472501694331934218119287906,291121621541477460303176515840265360485,29856974723799453788243500499113062,1644360053834124834132871930343378427253864,40242836263157024156072184019194988,1481004570367263352856031381048371540399214,265862475865002157194043504385235358832,2613538739826554217584541490837301052052597,32453915510862602248077773164024953,42837340469862738669863241236419711,43486615319706200879726026239841410,149835186235538391374247067939256252294999589758558228914344902765579931523424429167946477078896022663,150928811597929897336433319052815062977676174474004835132557788068784908023024117129558233667407549576,45110475893359959425771834543510665,45434994447018386152554990564086922,138791064715,138792375436,138790016141,138790802574,138791589007,138791982224,138793161873,41944676733798531495709248820712594,41944914447302065171209562179835027,5120248157181329974775091893396,139867362453,139865789591,139867100312,42269195287456958222492404841288857,145238496410,145239020699,145240331420,145236923549,145237972126,145238627487,145238758560,147921341851353254483419456606250011215927043914536893348196576386325917110461602904306231909718004897,147921341851353255940421128490528333600315566506526668032472353484971222649124975235125903049000850594,149014967213744760445605707719808821898603628629983499566409461689530893610061290865917988498229531812,44218049870799285927118155486925989,140937827496,140938351785,140939400362,140940448939,42593713841115384949275560861865132,142011307181,142012093614,142014452911,42918232394773811676058716882441392,143085311153,143086884018,143085049011,143085180086,143086752951,143086949560,143087015097,43242988661935772078342186262140090,144159052987,144159904956,144158790845,144159577278,147385390271,147384997056,147386045633,147383948482,147384341699,148457952452,148461098181,148458738886,148459787463,148458935496,148459984073,151202217938527772369978209946926443263956798060876712002835232295940846609260666789141501675252585675,149531694284,149534315725,149531628750,150606615759,150605436112,150606222545,150606419154,150605370580,153389468663310784294350712174044064629309967491769924439261002902350799608460042712365014852275639510,42269848960903835281478738002482391,42594367514562262008261894023058648,43243404621879115461828206064211161,127616597381139409817474135336864093402,42594387324021037397513925176825051,43243424431337890851080237217977564,8762595218031459531729805416699101,8762595218031459531729811590747358,42269611266746657269405941041075423,136919246339342239578329906315002254560,44217594224227918884573400583509217,44866631331544772338139712624661730,45515668438861625791706024665814243,45515906152365159449172146427663588,34401264526974030852492955592594661,40242836246231619887554211526120678,13551206771318350765844914448818456181276651033651117480864088162166135463014103240046789791945959,26936753373896771997326899487872232,30830976061325863755319075576124649,2931508511770125558515583161578,2931578632419250345192301827307,2931520601028285667213412930796,37159692081219339868212979138925805,32291636424574613711617968346076398,3763492480381300689683561190639,3644650234838872628229737813232,2674044787859293618926168249585,4753999269073784576075503768818,4516285764802221305012859180275,4516285765982939033117443495156,4516285765982939033116906624245,4912455596463784758257938601206,2733473164185317259833700914423,2931567749578026538715247285496,2931509719957967308410813945081,3248480404358026903089242707194,3248480404358026903088705836283,216680227991626146631373964474400740604,3684254645279851767947855533309,3882421773158038008253802222846,3882421773158038008253802288383,5051104882929962842485103203584,3565412399737351657696087250177,4516285765982812925730270483714,4516285765982939033117445461251,215350837716757361801984392577199215876,3565412400770423373424914339077,3288099321908733349558586053894,3288099321908679299764377228551,3565412400770423369019350586632,4753999269073820613670764811529,4753999269073820613670763238666,4753999269073820613668615755019,4199315081582879438439014733068,4199373110022220940639400629517,4199373111202938668743985861902,4912455596463820795851050587407,4912437462133768681051288769808,4892629212726920901417802077457,3882421773158037992859834127634,4714380351523042100809141458195,3565412400770423373417397097748,3090043417567351111140193867029,3803107770711898492090389107990,3644650234838908665829292250391,3149471793893482829642153792792,2931567749577900431328611144985,2931567749578026538715785073946,2931567749578026538715784156443,2931567748397308810611199841564,3248480404358026903089244673309,3248461060364195340917863093534,3248480404357900795702069695775,4496476307207441694694159095072,281816538684205374286563181400411247905,24015492156778941549673108507727138,26936159182022499016046890506032419,34401432955729768767786889899152676,4753998063689829875798022034725,34400789156790314666822143133881638,4199373111055364716153771660583,69726928093785800535333189592252917006910518964946338178079292166517057245164310150305809239369684264,2931530272877618485211369182505,34401264525766285732600836907078954,26936277996459205673996728802874667,38944762048520955777487549300512044,40891863459700451058748290502497581,170161873905298692911489821609418298670,38332784104110905673269577498190464310254062618683011987255388833965481446830394791113682525816397077151190455599,4549711394572603867728902718383357571207632178,34888101768912445249870628528559411,35374939035030261663501614721930549,354244615838900883189965544579389297975,2341300877963929563555027906908830953805116,265862394982955378107340423002442962237,265862476172014914599450145013847561534,34401264525766285750615235419706687,314022468434732631766967415608063219902237430030661805733915962631742939983330563467953932216438542396846075161974083,244588336937369961579110928389862036804,285803330275256584802972368094839117125,1211771632446285864209556326897961567529964754169823082111746315458000357749575036533531759982288614561096,7239232804119049745371730425634590856876680098575943128531986326590802,149835186243698471462217664623138452328195350421795696782608269728714886034795545805517217062279288148,372203474579307724337596985681841821015,3479275619725248328983523385117586881175983449,40242836263157024156074383848740186,1484762178059136712309388905867018780776934723655472476,38944762012251852933385782236812637,40242836246231324307301269732037982,1742373338559495459771904199387447418688863,38944762012252295673273344550507873,2874788520043643710325391624171279861749090,212692057483963869696599885472127685987,329669314667782341296265610299314705765,1229689590383708297894015865142509121660574812799148538297609407868025126921720749908131568705312867325286,1382959088455466400200887752725175218159449451033662824,1256566527289841948420705172509330452998034558765964332716409277079590629375882681252702098624572152714602,285799435537612702230394078295844394347,1269244030291975655258404663307678342243289005149394285,212692057483963869696491781488079017326,41378651200962698327495734434960778,41378641290187205579067107781088652,763345603593082525353323654687412786581398121188038062,175397146440018657051985400766827420561547909273009,829430722490879618731146630074117024735892011835123750618359797171,1355834505569181663658741819946406215292341,3644650234838800511252675728852,17841554510290910000760923298799505608838485463,526859290407805623057734818694100441726826798071420380,126832543455583279642595095082953725521817038121208691115871364820943384290705617455748575,3437802975896712768812938859071954125703714456860602564502900674663915,126832543396297729952873510285497326457437345007683487378215521937362717019841666537494015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18797368129727366702911167221897643196821061228396847652357184225085979160429038048507801493378073100094615550840265141790505125175531802541667093769263303306672020473414778133766064017971831838885858161850833426665578054625202374383271572329422674691106826128533318136072702812334868509902202100550349839205709812250034387196534759187080276301861850279255376956454776505516111050990217574040065052652622821922673119376963872085758247837658533488198288356643978523280890896012514939228322217183462639688260126346684732130352691877024998081677156474775818861475867768047131978737414187821197695845632259344746579805564489484411756726367204396717199845533070123413709070426631990355353165237400723281065430241989895570373036564168271578656369683787881405118491929134916009221821417463994180868470312441992710603132315847973173908458060020993813731908979212631498222171670636671573381843014557946169896185255364890739918459820044019041572230826028509184923262404937555231230830363154085644803242079690154377275957164759146748480679317230736854237209160990030188917224719926262116829041209116290936869364960856766206327654586334251885547880271922835309543099743940247813072856842454365045502491810116189223345848583379745966972884374100237170564759977088679477647000088637324470069068858721247575343182032188015739293590096884309555785534005161454779298614489623413087387703451259420435916697847939041463169536222778369839703815117782981927143214486786236049242314755223084982449603081626777536056968373763696350292584595486491049214326062661462343383911869131359187362992080538120768165499149562933845046697539366877498106942326639466832771083033077699507250199017785710115173343116058103911081567674860508012190576127606201479772544125795292264639921966881103845145052618284846609942215208003449006254897983982544077610974607582678529157753960182741398954346762825620596492850404244757790833382963685378804055407598339885320015423681648618378414993595380470585209949313215067789149899110511874070141204154609510837210450818954318494101661567896400918738408764023923033436709840611644653860005597401083710765993895086250802799500592448978411825282670170293075214986887018194509565788284400609448107155287977560161404297950817140235564629375588698600988879642248556401161384981321092863198502669042956058337759924953141507651734617450872108757026831877971098960157741829869600972016165693891583687941586167752074942599416837104254244694575935641472414056153419297921759028362663556199903446667568850245632904801454171051469654869990791967136365582945565628197625105522344576196056918970953871314902743258432219004297417608920296811898150244050659663447076917058134551467084758741570231244755707096981707600984416250945624267612766760394163815077169009998999068863668761710166762526725026364244011036895786600561495223404395348055359941514495820443949702352354138986815109925537936633351535183210595260280403649428299885651936465500390354764403457286861678780192300798104012380848026057247759055065640713492283240024277927537930530285916400219107777103694218420057274932091840008491537438287858295403046779654515838093270485907835378319626767644752889099399670109547376022405161207845148980444202127232305873173975959128633978283135008100677493672123124698923997386642791757320708357588716264542071115757109378682313428057338086461737124274797559711235550233974068489233138300463948620385313086346804913203565095541097917802413790734257049073559267593470749325408767045348976724984500878259914008694360553306070523493510913724080536766862843401689079188950340990922879709606643735390183079308551295058175407234707512094758122460464481556068980409159334603820974967223612752406953752444271450966779061199026585079756235706140255309566973033088221395921899259302821542520222320497400882153427018898760824573670351731690257590098689184763360270559265491265008707482378488797384499826950190146500500639612917680887029722971103717462061405079448055495428146276155736096673905472047111822122778)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41378651200962255605644567039120909,41378641290188386404914592797890062,30830530399283615249887734573471329,1287211731689061390534399006215223190654449637381281406,38944762048524497642419495325669001,334986226650931676194563843172215821965,41378651200962255605644569186604686,41378651200962698327502338215843471,26611383109028836191610010159290001,41378651200962255317304222540076691,334986226650931676194744017943636219541,38944762048524497642430492320994967,8141604095638547892120304075643675190909192072249525737117,1256566527289841944939321034129769750465866269028605738049137219056539006740614330027086395308881989441183,5620408538847735341439116704470729969573631649,3644650234838314113696827479739,5538277075787148427533634711452315432740334498658771989171995308273707250012009259474044183119987626584225609381690054332,200727544564406592507241439458740344510,26286993318060046824709804441835204,4516285765982921018718397142799,3288099320875715681430851163920,230707052570475348830999235517642325677281900607867133570110080435724025435923,34401432944849288871359028661458709,24502874186638529325942269346518806,1238648569352419511254861495885222196240893105050728541769937306248828671771173042464039375362709132515096,34401264526974473646414915732412185,369546073282943220349425811689477052187,334986145461851586930250754379193521949,829430722490882611886499883763293505882429414782748005968207812382,372204042546194121397460360335843202848,24014927625896553688260121381279524,265862476172013705378482625205320029989,751327671079381300143742187551609514912241527158019878,29856974723799896564089489206974248,34401264547527393225536329593558825,5268825141150053860269454464812,41378651200962255605622576806565677,957917872726526151593719225228766893514713917566523184,2373973971095984761285114265297955621312305,24015403004543931401038843735185202,111667484381026327403067590050614646581,38944762048520955777469957113124662,41378641290188386170687825192130359,45369565804848319918355535556217392471927152408894628567516520823998798350314721463864962563863522567908409585383137408554808,371667484778013223283355449939356124286414206431029194999109552503008417326736202384461422244901371100358529030311328967760647994,10073617124423338400792209683261267759864777127363162758366603135432408786813616635327912916722997189356394299,2572469597739868764132570181848152142345088900398148088848619716902781270038661807257750677118936179037929209854121056061,329669314608361220295993045049566205759,4199393671353677495840956225345,51428123614920933093721679138326802435393016487147196809353049,3049099504547007381474554782094345973372762,334986226591506925170187436274468263771,2931567750906282192812317611886,265862475864986437616253205729169938313,180786690857339584945564070951157766034,200727545010072261828227523482348885925,334986226650931673833344533357150345142,334986226591469448026535107444248156119,126832543359244259630179619493896267848968109156253794356810845869762619993039040279582699,126832543359244259630179619495704195757389881698340404078539675643532575136235356111869940,93181836463220990692947061904435229981499911313407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10812243889944128647064205368115838863580537565835635269203609736159578591656280913939304476706632758829305860765480853769002372403930254366433778425668024852798937695103266809283782985270492145741458270373431341629515207038317356520140812182746228523962413918637620115749650556893854556514226147861891185554265512449961135304472752005152412084064609607952744828293685769012137278332106312799603270206276699104987151151835360860721923373820663622998629573482186960534269427794275443018397391759250981400833517667580808335449039680436830786037933004266131857708797920977117383612502802876693890752774959430501575501552829730168094884984121374505878966004987464523860189896374497001878567122188782586365817230209453625863332407215667272935840538546613788385805936771156249777279702238631587100450738637562564984938069536819078669522181760929689810926895992493179695109889417499961071293454036776578431587534085198267139135814954838626414183024361713709127516912466049465381303049399137785345541028781070909006455142324919354082889276763286196129812045459884548539336943372513934959014000154032241541700321865751564855556947194481503170981272809771420380849363514751520277949135971928749047831262538489274042824038892567960100307107301206291604432054915394796396389108445272560112255867650757937033346388824163259158584036143857139598591983043006290451282838671841575848437691978460602666423362131960033632658666059020839655210052563169961861572695231031722218619072599616014279362334952267350811088438020543958304469709125836769865465684500020314087300986703685930284351054939929990005372602806403665650468035770533419314454060029010201133025977676211535540963792248400980012208092319532549323486206569814210856724496501558156963451683544478560738313326484913210873782478154210397962325559098134903997847971320102877315880982337883094258818161197260670669701586036424135863100136498011535659129958177829251100055401286687385458273859827782833419944357016423836103193789622114786506335519442815950970870498606836354466844781578496828002610516113078431566126506304933202531783398335854332999604950971670905188085728369291034731597657207777556944765393034708894595288558265278924910875459967968610789031426930421468035855266003371706305284006890514394177329124668588606468667732587607870236069347626265916744365234941283639555343182902866785507569404199224446954700305014516073326828042215568743292122027363972059477337961257415978323236910108107770808498028994222017727381849546738438960427865132211638412424355971137743045326618081111615471915977634008646908741636435969720947098090231853481482937347238504819348431667826967792480697712554647828194615200254911918718064612067617882453060938947966230461853728127462961586481881918048263408256892142709524495372993923502493559609520829475517582687710633115649153368288563405031528435128053866053253607641315772400319598910159753698953461369468473118793526359135246599671052418514524895235417430544601904111812288974992176399967486749974822994218550788692801190502747423215975863601759587503585254595982604554060937182458364426570039988)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25800472935574820990574969593108507,15482488203032746536887160582751009258907239887238012006446636458415785152417819105365,40242836263157024156074383580239958,40242836246231324307301269463537752,334986226591506929154738201590283114585,334986226591503298392206174830169167962,3049094187148236516265884678856758157973595,30830520495764334128664042811562076,37484250253795317373508972888430685,353583896776798888393265819896591226981,1030085803425866628615685380200,147926214596235318415193077507825325394785265202292491943770014759606179289602323350212839359738124396,138253991962742876746046859520825104494,116933334073062274364467678859900350938675508713583,37484418596715551046588189586692209,41378651200962255605637963526412402,41378651200962698327495732555651187,137187072116,50420746497902202079889737350110888934293412654479100730480757,354245183993966258135752028319805184119,2814898825899734948486219871193763530479738,307070978079099702552186973643090630779,446104400660633770826766462,289791500535351403996074101564446775424,40242836255903469112283620210808963,269408099157023010857464874322448136472502234062624902,362234832558000212017263669949102102664,212692056859965925798992848436161452170,285803329829580036330057194135986018444,36997502145959058812132676432304269,200727545634048443732645679314963470480,3644650234838908665820970752147,41378651200962255659665772335011988,22124680549787531966599505094049096421189523607,627198254737887125333605419937766894967440294335612022501679066416786951737341329540631235834936740124828,24015403000916416018380011912566941,26611551471292030570492455897831583,25963385847163809301628271050365089,31804799165710647363615147497199779,329669314667782341296247521126498343080,1851276984359812158903595012172658842048681,2901971893925831704530549098773975979366571,122151213228,627198254737887125333605419937766894967440294335612022501679111018277348798587612612067817160456771049645,24016086405474498940258565040117935,1101598098692527218811876144030529353169053120180230320,627198254737887125333605419937766894967440294335612022501679111018277349528754352298160948557666542786737,30830530399283615249872344632400052,329669314529122173022133540928552868021,34401432907372293315395946845313212,24014927625896258540359344638302400,29856974738307892383735677411694785,24015095995414188626730668753361090,252563705030939839788697532302248220867,212692057929549747847329938333034879173,40242836263157024156133766066608327,130423336053089160545441110673587362677490211059380968541066188633691598655529967849337797632816421064,26611551472501694331934220267067593,3288119872614595078127415236814,24989711416483701102559725712349392,24015403004542750683297541253535954,354245183993957794326849152608494524630,180789044280397931634582743388680100056,24014897915335315691232747059419356,212692057483949362586764518720271718621,348267877318712142683245419468543039713,30830520495764333570149508827224292,314022468434732631766967415608063219902237430030661805733915962631742939983330563467953932216438542396846075161975013,34401432944848993723449451261204710,4199393661761154389335370635499,2057533168641175348292321216443166787852099666303373654113235432531400895141319766696779684080,4199393671353677495840957208824,24015403004542750683273349849848057,26611551472500956462171267321207034,214361797380819262619868895723232212008677057843771791248281724532284108461635319529314558,1756051844143671399381965993764718280775115384391941351150493827734988893821758119892006050051,162184233775764140360870569237741705481,212692057483891332376283350872844179723,196739779833645886687998519554443843853,281815159004974888111431000675795245326,204715715834672573900997489475398572303,40242836246231324739686423089125648,334986226591490000208712833665045633298,36997412994932974555168432090945811,329669314608361220295884897078341966100,2429059043897729393759069477182094952333698615726450499711153942960124708368464210102887636750181141585040686010957398757979893897501,26449272401929003310474641363015966,2901971893276794588750624522022908462209311,4679294934583850790194040221947078162872810378257203611725511332271176934427538426649619448952196908831578400,3644777172049968201886193948961,2901971893439053865579837921443282954590499,40242836246230734389795478748698916,329669314529129429971270148265547831590,334986226591490001536878406972133349671,40891873363221060489669272447752490,24015403025095670316473141196265772,24014927624687332720740317417150766,38944762012252295673268945161787695,5051103673118321141768980502833,44706482361501979054023054600789240047263850452731117680558804273934834677988109305279899291176116729292627652228002449824051,29856974723800044570442618959862069,4912455596463658604682418624823,40242687687381390667784777257949496,40242836246231324739686415571917114,2896650335486922270927977336381814061734203,329669314667782341886867595063940651327,329669314529129429085700331937922980160,3644646608061341673967591004481,329669233478722800228498581110063012163,5051103672675887553964964518214,40242826342710420034693485685021000,34401353716686922271041619294886217,4753998062509238274873430645066,65041908008317137881781279712488734027491754711377,265862394982954168886372903193915431250,30830530399281401352353118770600276,4912447133983083493446827645270,22124517209599111930889837118966118070140541275,34401264525766285696563237355788637,265862475835275876673440246468148992351,372204529363633854591404245344308795744,29208918073457376189238369511020902,354244615838900884223001227105633671527,2341300879343272075559443289259857728182637,38944752137747086234360845190076783,5620277838513471104152997434859958932336875893,1287211732179710479923571814735222447685150040179251574,334986226650931677965757481639330191735,41378651200962255371417799433361784,334986145461851586929980538401551292793,829430722490882611887124342746459633731324248616651903312349501818,829430722490879618731146630074117024725988491520840708419166804348,5138008102812771330732895600130186403573270891197333688333754181335500054480901864410435082748527201231149439,334986145461851586930250752176412170624,334986145461851586929980536201991166337,3383679019506195164679838232448158383390542095068301686511282872752516,4753999269073820598275452967302,334986226591506929155026502343768938887,307072357312654849180151616643724155274,212692056859963508390201584337504180619,3248491284690277327364642052495,133425568144,42269383506330724808859309045881233,42269383506330724898931301593291154,2814891514334511264904423498508034680887699,36997581370494795833821169830861223,9927211742985907636711783125067890735204306875472583038477535349559062168974715296274607968786593874071099822,22068687892318255800852101250423217,359054658098656165780101557,54455112777958980426166,1426203646406363384273394833848,21905774902143333542426947486849465,23853123972658047252902510973786554,203386325559850936588295129537867520443,36835133924361464071286379633547708,36835133924360283479665662222244285,3288105366537777359709937375679,25963385919706884966298264565881280,4199373111055454801342875605441,71786344200857757136093960369428601283,41945072953197184699051411765303748,3644650234838854561045811730885,3644646608061449760358647896518,24016086405474351366305971874011591,25963385923326578659207678086093256,3644646608061449813135206029769,3644632100508784434046025898442,627198254737887125333605419937766894967440294335612022501679111018277348798587612612067781131659752085963,627198254737887125333605419937766894967440294335612022501679111018277348798587606566700813295565496490444,627198254737887125333605419937766894967440294335612022501678664997914902528879250495496698433025576376781,627198254737887125333605419937766894967440294335612022501679111018277348555198697368247772073089755617742,32453915507237153225034192329906639,5199430377267353556949168986576,5199432795414176724581936765393,5556140887739887628072771787218,5397655544949697129464526445011,5556111869978225804651614345684,5278660957928441062175480715733,5476883707463961467058070395350,5159816296010221388152397011415,5278658539781617894542712936920,4753998063689829893392087128537,40891863459698680045194426265115098,5051103673118555368540612794843,4753998063689829904389082454492,24502874092334789106400322591857117,212692057483891333704665096964461599198,24502874146737336648951355551455711,2931508511032147689380639906272,4199393669877974005338281744865,212692057483963869696491796881779104226,4912447133983047440458673822179,24015403025097441167866622859057636,34401432944849288853340232105466341,4912454387537965128235332671974,15577564092362419610404890259659239,180786690887050145741343654714395564520,35374988619123491063346348387080681,5138008102812771330732895600130186403573270891197333688333754181335500054480171667944469354745837800998935018,265862476172011286936547585587996531179,14274088631969260427988175005441735774836398572,38944752137747086576750978258147821,151203619704476464822934643324365668704493481476506521760025976001222892153490462848490868853262359022,314022167692855073746651633526385759563607674666502686789346354496806039722310171102622911135283713043377957713844719,1611651070329456825902275018425158424861168,44495928696170309440469053321177330833008503477410408964367268889779971291280812083200025187308627497731439565297,116933334073092181426079129646202085038728600099314,993848156205877428237179536917616913653569662451259891,181245383025747839290583665398798318501103398197748,84326752186846292131683700259874751194597518552412647414918472752025347812912546385288940332426242446442732034549,3228176858256514764244835287488571927606316246697016337108560292342554605045869665705624603523547951393765087765021694454,883695410659063689620572561722972273280041325742381515154728786423,45369565804848319789899453170809663555464876554120139369954516901551767575710105340219830021021976082673996259484882840951288,48552154674371923909113,211377857962360542766936602234351286968074320938987704943638940670925151479560119276116474,43829788191502278695419,330041766593454182076881404,37159692092101738298115086899845629,26773830569670458164952863059581438,8762595218031459423623622881810943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4211957226048009600733160999117077647882515925425234503975366124216573234734758928781254219232343355591554867908754107684277074789819924375820810214136931063954550115627595797713579544033054521033857870077005839483911068732205501626224292308784640093700273057399824262167018356861842546148053100194458637074170125528789146770041093471623571968082610088153186595957486854684013432822646265318812516443664669153594415219566322611372665104257496245201628383783980301536780051647253003067177259666699455677587461326033176509388691056142291564466022843922212323595495688323840588479639891155436784330630168679180146518849449783148307207387253533638719395113274724378434538750686422140879089642957253798174837162000990115218132381743310034908264220580421800331109272826940531950114621023092808880778187716767650000137959733424121188205127911523848702355804385825709233141242294963837619712351208651718065394169643992702355734216611654713611340409138192210107176490175698593646522628364107867527690201991325157123842619027487978430168170303500516488590137240207998352854637669095790442048852261565901448072960752865910721155575603809036662255202908539425573592276270146492849240744981717839536605280794016993629305345261191393612687076658022614816806085982594502638969080702675116135746183057184113244327085753475244886457977801209714536953030739681369948455853417568098223454872017313037564523421521509866560149074261076601948913634097037934187999872772306860451645417421441027636530636737903693442244282491172744355453799498603514380377937640043666510549405046745459162997624662685532121358564240349868545034443567227080326683937308292008022125947142938689232023443297599683636443952801756476196639122275078360272004069818758084745477558331564320805101335151540478783366439285120009874285855886122615476199727251110970767131565226549889013213241496506190220765582504291210538767365412269799877894894850763455484452536397011436268167280695692223029411514014026220174244652505352679058703892595441674440843219605181541742278777421696103979436901153339401861582094286949477379546229039910422158883305286657122125793131123345910811524179881699973027095396907609920685984034483739914296113408758374167451108684022329868603344061027375760480750618289422407543435023173238994588940790674497709398325667665987334995556063329097522818000141966335471839030861337209414755297910435348413883775388817082391211836913860986700110555459805494798603809607570330684046538443795937964583084748796563004250106219750072706376177124097553817877190514555347035329578377277785430535170012751471742302534789941406024636440093862951646452741541842880500582614956649389001928272965391959812546988708007350569397470653627487552795743268002505130554544430484294223028543861511089126738294978957809971880301879003393127475890762709812094756863719695998267916146504172002727928816501511611192723743655405635363031609768565723729900003540895745786757451060293780246781212771995574651512057408387107966317618707040184233225203564986074360217384737098942564582949377262905966585023459339775525592649324530165108648761391203387869160805172893396834988772081448227192389075243378027656552804139144102221389453046252321097363174105119836569667231707746565430227363476701852178294248946895146972037498934564404996164607984241720060713935511049912424053473952166849323171949761246141255862571777509512969043335831668462086218527620520161271160765114989308277230890246398300195997929132644732945051908947281972177616369873827765849185848068098832944525636197103103231854652944377066998417086870659346334821699772248086650770895801937645045162213431639603330141870155617753792438762349559804632977906892106728349843187053758558604681006360908112590212620040819618823066026317771254811459721713189232731762637251747508397799664615028118350205972147240702013522962263722838961441938320809156524)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8762981469831269181649889574099456,41945072953197184699051416328706561,14274088631965609663631308454577677358383536642,137186286085,1666118846724368421419410788357719806024198,5138008102812771330732895600130186403573270891197333688333754912398534599887386141103707978438774147009059337,137186810379,612000741521855866718194792328606794884386275494466980520300130205079727609091500791856212737798741537743343670368784,42269383506331905562609613042522643,180784175838518508550489500568850274837,137184647702,1131152304994536601205443025184499423301455637538341553577752211051441978869856531786450910595409946712605,5013510074547043278077237865642054611103302639723501873720111133241115213952867688797858735125932082615240635041137662494,5138008102812771330732895600130186403573270891197333688333754181335500054480901834690200076975308159060122143,334986226591506929302474347539024583200,2814891514334461750929629542156324503099937,24989711405600417246976269611571748,43242770778445114142980012639427118,40242836246231324613532849448196656,1039012195198928974890431442893998226218746750208031083370994449543358749525568336293110323761,24990355211792098100055484337363506,291121134763639718960558638954847083060,37159692092101738279995128829876789,4714380351523042100796253968950,40242766921589124758391021220960823,329669314667792014030970073047151057464,34401264526974473574346326309706301,1481004571746467187767210688394810408147518,40242826342711010330506043954993727,4516285765540217175348414257729,24015403004543193477223899436587587,329669233399483760924227053562556226118,877108569188086326858592598543887985618277684290802119848149228105,957917872726771166196340265089409001712146944822090314,2341268975356205881830385299460412090522196,40242687687381390649757184340433494,29856974723800044570458016686971479,38944762048520955777467745472911960,40242836263157024156133772509059675,26611551472501989533882590584609372,334986226591489999765774803113902611037,40242836263157024138059985339193950,690830155861361800927068226231581880975485250346980535316983658298793927116374021366042234980127765328209278564145760,334986145461851585159093107324897466978,247246143931453811874062899689528367719,43243523518530599723453031593024104,40242766921588976751985115715246698,265863855375867962913309200400767261291,40891873363220765341770689896258157,348928596598719402675954264545849154159,38944762012251852897356972601285232,301056916409315745814026867,73348740552325189606004,147921341859513336028391725174410533633511327169764135900735720448106177160496091872696643032384117366,5457334272644284525615564905125109936647383153366805359750487613758438477822833483651299371184132711275916772591181863544,446097317110909466358946433,45039895208108330088133805450452427559903359485193129208673606212295006632632832749528032122317025795571569592857355295496835,1643333277851200350167818181110087466559919368892455559,19960139378827648578792758921861768,19311052775673282159532403795106443,19311102310199963560172665677748878,40288013329350044785295,2989205819798157031505740475954141049461392,13069553010992042246355860416995210182237063697913593567892,16227710467706179821688084836948630,2941563158437869562961677032089,281815159004983350592168292084633475738,2297891170954439507351533886112,34401264525765547826800286557706913,690804753914660508551703243910664536833602559678689231765629613080906854202338905957953824308842019494157852099058341,112498021908509621698800235128068180631269600057280823090223783,5051103673118429267748898937516,627198254737887125333605419937766894967440294335612022501678977213806157614848763397758181270287735167663,42269215117471162128203851665414833,2341268975356205878203607750531360696507059,241810844817343906045172406,38944762041267400769710189517478583,334986145461851586930250752179633396427,225985960004859883121437423467369732813,47371563053654512605907,41378651200962698039232371055106772,39025891686939104270054489901701847,41378651200962255371417797554313944,2941454345225658593522458630874,18290428007267870040801644587693449478474496061127911722798518216648069530459732899162349061118690,9188952421070963713658860606531703341127867109,13732465152881297704364014811889153839608921599601142274790,135891462865046688899370694357103093706484612044624224947854838051071175614865035326576909436091210475,39025881766491910105069208336800494,904041075565377921905630841241999991822377204750490352,34401264525765105032823350836501234,41378641290187205579067105898109683,29938936276057447151195979118975732,40973002991963080022816312572418808,388068877769407265973050106,719027789167177097967796353231786351897016026478872624468212063740663241853701870847887512153762885114621,719027789167177097967796353231786351897016026478872624468212063740663241853701870847887512153765301033728,36750111991715876576002,4199393665450719392253900004100,5138008102812771330732895600130186403573270891197333688333755277773943932613115692041842890033716521836059399,338973910638288843731310175021873175304,38944762048520955777487551446653705,11463938866548280968041886031634095326540864268,47375869029320257706765,212692058048468163242683309094334929678,115709614863,2009110840776696811857920514226550019824406,47374355643907492682519,33055370909107614124928366931921754842792103240585250850760827108850931851357939299180133734655523127828151658452874661305116,1229689590383708296899369392322935837349810316505506852110386176758499353772268305958734599685931360426781,13167719555614527817531649824205329782929833043260092816159,25111423198109535113332885581654124277511383157483258131880746,45516143836856096875475240364940075,2902094853357657266989951594485163613297452,2416733410593332912086616513327,2248356640289046589891889732400,4912455596463820780448492329777,25963385919706884966285067473132338,25963385923326578767318260009835315,2009142084206316353665429595411869469874996,14318020388176185384215104365935133688061860661,4516306319640423952865722374967,3248491284247627533779473308472,40891873363216485354799449295821625,40242826342711010330433475649772346,29856974723800044570442618154556219,34888131550802225155689387042216764,212692056859963508242483509961071532861,40891863459697646595110361531947838,1486422505706640579242003248976725815696191,7258473630585043336981404548618150312086532377698063457089,10293792991558385269980920441879242089184267401417559498891414399888610427574662409228563653313426539264711490,5538029581033575045915432263607528716312989079968012671175028826851116395515978791459776650275736311481328617841554987845,666203901988615251419460702064571760527167257681678407075486391077237390744276023295024785006554338893053413845736262,9927211731502640985023207170447503733685860761409529194067405453161590358577803646832698988837922936610462535,1101598098692527218811876144030529353151034323624237897,413046755310814839438456815484394333870361783832884797891529513802,239227959201308594727638008130573254013699865383639177120304923376942083312261988305967947,2060145019929749903983484869452,1747809876437242430098969665973495267433293,4549891071638355204385111628441567045143862095,3666789719276512315456063763177430312152485400690004678232143409814353,41378651200962255659681159054859090,350926333013140101358080030046031256403,285804709508811731431063030512051755861,38944762048520955651366955906538327,980554908393378670689491458906,159524560086853817837866151363186269021,307072357471128099317891038203374672734,2901987845635574478656286654553290894023519,329669233399483760923632574006180617056,341258444614200913996833975057638725687079334980983650,26936109643867417779956117622102884,140911798570491501165787385638741744486,140913745681813451726148126357649234792,37484418617267289493531560388041577,388070943804739122054142826,676071989424573681685740898520316422534098181610220994241665320623093654368330384135903007748375472951303373972413291,282480259840127418054408643319870987119,8385602143054879473325555974024501323209604725981899054258973417972748793853178394517523078810017503025142643,676029001591012578299985578022416496828635622731042876249084795102618487603705071776969304745302048779979374605736820,1069699889406013868998261840759,1486409877147907927196495103754901710281593,319700023431096891877448496178315828093,219341036752613524056229324944207616894,16588313338018394641036461713513557951453835346962991753240234988722283223992920136833589334612863,39025891686938661836466681323133825,212692057483963869696599885471322250114,24015393153007870083274670648597380,285804709479109633116561196507926567813,285804709201811064316636008327815830406,40891863459698680045194425459809160,10714348989236863493479010997287351331834589262840004126247721010451671607860103823046340887288740,14318020388172696730525442357800960131483147177,169496124003323447108306287448609430442,13634588975388199043094391367419139333993302822670820973528,1774681917166895188189974385447696109875582745595521448744061175803521335748136599810558862605701338674790956872603354610357265079286,15482503044323701731716539172811298845191704363223147377507735810360343082006364036095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2165015324465838970675698164998445028585074703976193731558857882230694689157713616589174297530315684756864307236156648262932939979922994937293643776777858743975183360719157043039616221159814250690609486200667759921331603313245394938764068618549225554644173066581318816266952380424260553577521718208388737737590158832654857168063132447340713852154677278118363390816643023739459728223669930482022242978898118256636005010185844322584817161636973257748529387587454889636962213548220915834733663384005911823326209683493242111937551170848593886896331129862411428080576748806363802169187490828390397372340961794147482608505626210391848087399618953869316772950518871729197109214021015997145103272741497908087123376463006535228249651349031108656824615188202625693810862735953798622827250355004450886726268041087303327964598535592451520441800089199697611092379353410277674393527038624275910901350172031989873144422926343626035651926019540439526899323881950802075407482483143197832220095934337804676019194018600014369178317198236357243897742010903419442700091712714846332780384976287928770161618852004249597205271337578051226204339271144792307782177284341101486900613270422897339400238288674416554327839175437768848851686431540435660590732917586397899540642328827086637836840652619320379965838723205561449901870424580745209880110479467722470654939651390778087136639777279895444406512082754238720732348300012896273638563947282623729206955744384154945538709551294769083418111881368547053093812312286600999396750381251467893373552132536041026265077627555384948022350009767398774237930579652396879084017691774282887041654972670150266725198539851440206296197811052679659797436603171446824057659791057078662446997771277291969905887059245607940061629536931838839576097022677879102148471662053254374687659390455337653962168236184827472403539613527478871053657488140311596450823611957094115797671220482752168023404239299556757053669809544302576255008325379675468553574026466021786988673732096166229523850530111179373708132746209215114222125732365698562765370745654763028958210949409609793701813015411210532969950911700708426789376161613811601036281275099419176537565728371788253569413417053009273901886679626258317459506833213582720093961198364056591206970245932454786937074748889688877000844072831327072030236401160807732036719410185033151620130383685116238928542843322859080515592520381859033132516018486164776156093002228132939412832648702006487180205347848178048642144180846531701350470785021498242479305180985461321823805273012283720705344454070628801474531289029380540488644495069172407098400291591689906856440453786133396128996810068936668521884267044039516237395087063393818650339998076223772425018754251505721482935434383969952935870936375543653651536002973921017657710243426270729717409861574789929237675930432215959099078657039095822731225132337933383851661766921188141216994364085381698477796857668900182004531758550467932187471284746255800597461788614984080593213908915886154396628055754741374240502236816140988198072895889026193937801044560480624081527165775751261182656605948530356022207417265170741808699511188131727683017024898400267885445462287803290546925631195833606597931331944976326041783239073934791794607346246165827729775041442930010020451175307605832364218235865819989773074074472518440409342104890898299715314373708678663364592881616388586294893557503485907720781958591024010779027821108979642375372550827037765638277963114364519390961306490003967214701734662932405916207068679531465525802597245241873608814861207100240307242632423801484657903815169525748448712200926085782151992238430555503921040790155368800635414837610160516588847084103260733764982402043501523819237519936542134811938814120813424305934)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [571203542558136666567694459102830348281595041933587774758179779970250363474533235797817387755039256321067,13732668690003615864693781575792508071997690160757914475566,107065778460608850265677198616495065101089477778196250826480688,676050796176306728700180445932342029136365357440515696656044104051262891761241233222242208539195078968203071994305589,354246563187936337726579457820912327736,3248480403915251002112605723705,2177945404801116462586411520497713007828028,40891863459697646811283146866957374,30830530399282434243902862874025024,4753999269073784576075235335233,3387302585072822131430645242950,3763492480381030438511077399625,19898984786588323845874637804663848455129054695417606098394176899634001587615385681537754292763562776094811185795526159037805198598839429,4679294934583650541409422636619438412748182908638350714867207134203122411114127684049441197845746901158304946,40891873363221060489675868712213684,4549891071639085450359005602841166739734109378,571203542558132592495741790130657369503204147118800808242955593283107714466835446172855759095027208396024,334986226650931677818183599426451021049,11329566017580634615906183068376785911012935393963829304572,61846441990025262051576792303910200922375582437207864677431658577259142399,22068687848796336359231651895090432,180786691213871154472293705198686739713,921570136329438242433468261916099306944085352131808833627187748100,34400779250852296318503275804761349,760297032675634259988196489846391097636056077808052380476758301960,334986226591490001536878400371842358537,38944762048520955651369154930253066,33055370909109418117552229867240189875439735809417976153696535948196051652628210811868072759866862578205273734748417732746507,2020969479665910978137331827384321584630834303935102747796737932301533455464582265609973406996,1252389994361261591570544992900283451415831,334986226591503298392764623382986366232,112498021908509621475820009055347863115289884623480265897680155,289791501060241607873256039778228804893,265862394982954168886102676221156924702,121319354978374359577964099074269142554329829448992,10073617124423338347828279105642073449499906236922183218219723570063860088737800118793013433899384680417959201,40242826342709386692691415841283363,7549614500735505621528542875798604100841877822919458419154095506365733,334986226650931676047007867593627016487,180786690857339584946068480707029900584,34401432955729621229871894677822761,329669314529122175530890734953051888938,33207904660844987030828,60277676139244154356727056080315730933618635659956298635874579398061633216337692173567569980611461135496376327470,343615579333458902830439810956124036399,1633829685563602234205859252460155591112006327588430806450741903671420267272091868483295485233,354245508532341465924518042068999904562,131516961415481661579058998819827172225328496005832101931358968098028813985891825837717172292637793609,14385576707224956103737065421041900144237483144090129704201548800811285338053153156913526577667446,665273915421749022365219012990042848335185806975604987049901678750016300563153954710827397017192861113753,13384332784137029502614398996274922590517465399235814227502676964057909612015966605735346118434203,4679294936498329287378342184739327383654094406020206017538891802657475188680085955137237526046546416908737948,252563705030939839641123597313348869533,3644784439772255565238909705643,665273915421749022365219012990042848456513795103686166235528588680546321971046479282620615462851272875512,24097988543870950591096464596049407]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 204528134903291693834148026615005899980660704922398755632115288919949342891378018937785415687160855264739486194132730987462549654913295608492243816330526120078219395151433490771690882929469762742658470251893125401593383061301617514868254862329306466056093305261498853213203854850375458532182409788948140091444961730105065508464445426809028625321710796493926625271800181689734936173952270389271174877943392888636761257578061941754643827307415649946189250304003261869387885153724657970945040157478320545705365569766582758969714064879131317774991658932199269829501844161990201086950899484031694783140720756926687367535369177395987157079521312600815101834995139801042088392848735597696400461629813805725370164575360854025637575483081911637863378974647438236767127322670601561125283286976493872924089427424576343796146443721212856357618614256217997330585412581237423761429990468111740125129276821065126829707879930127035401504415380392348607244123389931785991245004186266448754880854304023085500255343502669953183034190990341190532225889788441159143676618385819186347673957203463840981796004081375648906215009342519228272648480755837093844856720750632643027632752356686349503107976639890410724417113155183785311127581935079015335208263348085872507127698869332149874819407016052613047436862960375390861863032708829816662877538299192674118437873572038369967779514977418258204106794573149679962024170577921682221619150264693139578701680323298692549505176313394669571888906903772666147999519932625584602510187944160155224786591817337726856286880587704382211146515608473728801488297308525770519262401949841117847281151680685225667126444906090664379055990859677961733875222003914433724325375001439421223100100728465995966292321705784383310578567245445450834107807035254479985673634325026311827424310208906988062282674444372397527714485157914054184656225453618335306724092364806831201840789395524383234254699957262419459669772915443818327106015467950594989642080973337222174689730527924047280673036038237072180935850192943421204295939223398482779045976560532590665188965378306353438972273673504887563069833543398719632684276882434288416135681673950234144314754031218803565954332610202759522319185936569220537427583523084037963511087458307139752649938417417728260684117099782680929842237242826358694154740496444268049721091184377010424533850420798235739462336882899503489078744225702435617054284433489223019035367516817798206186098848921436143917322465795578848116226235367395144230344745996560716769607416810482384913481479177663454094926240288821842752287040361917832377461925609216185180776192482444803661390068443796742807260859035865576923682871433972741200814500520402848881449488443673018114543969116238032756595014364238692301230612785489569475178179869380192769953651938540085125892585073199181630598560979602670476683131838639096429426952424318326847138636063143513290707112779157293736015875517348253766913130050116239218613651761945229887959908547502307959558479381238461122599675705903608252080559534408526017727700031273986596937911115704)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [9913353851761654352623507574052257065999296411508395941104065393324065158906125015373368290024972,60127369413946628963323278210215343128589361794127482395180473088651891118036940553425842038480204065076683054609,34401264525765547826800286557707794,680979654312263181123998466206545977487159132654552325454859670804680182314165834571363019893099343786745925269036563,7798466497361187465354812509863896914252491594993436020826868722270994941294490519654752970369493994806812182,180786690887019920381739585985157635607,1508709613137665801482099936108461378678161753276816921,379100479028485395117565730861025092318829402665852095453780667018060747357856315926249281027834862643707354545803041674960674340,3268310416200443119517873315366,180786690857339584503274565343962734119,354259625654010887994886139119634030120,218001829652820687655492902081750343212,109484816916096976484705549560174126169676122761612103188028973,43242859928264339102089824987946542,43242859934308968200162970861477423,204715715834672573900997509266607873584,42270017320750506637071800070217265,36997581385003233888797828038532659,303084186705946492017247991068830637621,10348721929557946407712505632402277769360350779,9913353851761654352623507574052257065999296411508395941104065392188042245961383125475858231435218,1210126202486043979503086918534664523932421198696870344176589040765211582323647236332192899031,9913353851761654352623509451448599610691794615449681277879647621661541653460733040988881242136543,1742443124571133438546215583054389784125414,81210194753631472456691774047409220296632678755544430374434446739753075411882837374330052370162098157,7318424086593064880236943222314132079133971399936947062964071261860518699501598367040108402009476556675388542942776167299803412440700091515993816048376456781823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 967453405379849261101279832551020998283506404528478925167214066242404679996035416088789729525846671748777418847853277143316553567421367466254743343852761676535170601663607262218377938512581351391010283737918094459876870587249958948117715594134375820523228386429971423483095422699887402603514258415325482797557765631162830004105132638242977713260271362757149348305072891678488510823035687561784634058503358796888459841002174052730900121481553170903251548659020759141528813649313472589990370143934250540424184720856856134456620370713401671662375122076465208589083297800453843385661667989937163454549632556174997611789389881009844286218842099324667483716035710628660112480437964758817875645581138227506135747071548969228861581181304215148701885048269336861489161821148668923573927244341552402364743581667995317611156861037440297846320179794339637438616687547885861860273739980736451091346420481596903244693345605799375285906182014857052839044944454767759553026776065241386488942453190529607678448291410132741749388233502353317999554041479739225973588154589460697404394920297237471185456189729248407404777021707018130331475745556602409728958681081372284278493543303821067591234333561714563777335511306555952348455283016803008941808618838844160463727611200494999238034539851258963070004428652462804140016051578918113600839764346380517292292544787752592605159042216768416941679032942344593413768646903368428453350352922467341007002314734281399248275193340678561808556638437530152150903449783397375492652041848724971061823077564551381367584128648590808585743193039920971651957830086774178559452887558917164336033818570287083269817457589178008110410954525179811630521270057976800035103171000309190095819902678036972438458631013669118278433487016282897115054526912579005337350748617746252374981296001315058266743364203296334196992938246664434543597883296142092712937125880220669101345517138985933881230492720452157128760675359252608393834366137828390576073714071022272220962354483615720540583559006660730926475332841498673640475439090186052973607668187381936884572464988352263905359709355106419377511816962264348340497503871619634015135545678919744626635080364486269101362509013051887920184017289434742075227721448795921421810401699535593358672985924735670539591575392127356935720254852712389305063553252211859342115402294015908424013869940933466001068240267353909658170391101694410095639578685599464718942723273126201718626439437651451556755952682040497661761792756874262883047192454804059620637240380868638984878908117564559035918392315632280337516336598153211796741601588901379097565768260196062334250036369598932980839338264435642896769569804263773930694239736105027574970050967773459830056497385269714163790496812266626192741056305513172651317454660730217223212321593943713704582728081931994394108870491806513208237819475475167304377961757)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [42090562378242222741363880756266487018072235140688557574830114253500416446307547829782125075506096520335624085598,5051103673118609405130481049696,353595011656118440685056017081438380129,329668746621660526839036609379668762726,38332820853848377894452340255134898107489037572355592999819231072682953648580408792695515717075755485310889336935,38332820853848377894452340255134898107489037572355592999819216099233259068316696564300203920100483633278439497832,4679299420635788317193889191300646741636845406781688598610745980552118365305225652986692231920506794479296617,4679299420635788317193889191300646741636845406781688598610744152738434944198669668683294107701217787035885674,38332820853848377894452340255134898107489037572355592999819258011081132931794296210015631445377509709783945551979,4679299420635788317193889191300646741636845406781688598610749268930802359838170894363612817410798708534124652,38332820853848377894452340255134898107489037572355592999819258011081132931794296210015631445377509725179792695405,4679299420635788317193889191300646741636845406781688598610744152738434950844809627795996697653852404323557486,3228126370077070462981610318575134907997428791232322168499390327651480433310175148374359305938535851900546337860921434223,4679299420635788317193889191300646741636845406781688598610745980552118365305955898965422352320422774797607024,2572472061417274668739408456663573178749339203934101650264222208834705678035379115291443579480857866962823747560227840113,38332820853848377894452340255134898107489037572355592999819231072682953648580408549266980346041278553899537637490,38332820853848377894452340255134898107489037572355592999819216099233259160878817927885046067902232188197009465459,38332820853848377894452340255134898107489037572355592999819216099233259051983142952095157672530300874449458667636,38332820853848377894452340255134898107489037572355592999819216099233259068316696564300203918772282031173527511157,38332820853848377894452340255134898107489037572355592999819216099233259062872178693565186085506649083007423586422,19898762945256623998584031390353321427546194088917596381276286291086110464589911241282437371250432072861612050606159120219333162222854264,344805887039305541485336053216511755692555207654145013937547386518222748900269535704693715941022795706959530226196601,3228126370077070462981610318575134907997428791232322128056178714816756946277340713005852778316202411017845561516143779962,38332820853848377894452340255134898107489037572355592999819231072682953648591708609863540550309026689132206858363,394058394784798640500684853341691272948904881742226822272482753273529900668620692505597154034490825572822306435211388,38332820853848377894452340255134898107489037572355592999819216099233259068316031950302309042984190898385574797438,38332820853848377894452340255134898107489037572355592999819231072682953648580408792695515715747553883205977350272,38332820853848377894452340255134898107489037572355592999819231072682953648591707636327691452098560645527612006530,38332820853848377894452340255134898107489037572355592999819228079527600394891232311548978314128131229961041322116,38332820853848377894452340255134898107489037572355592999819231072682953648578414950701838341938198172616362139781,38332820853848377894452340255134898107489037572355592999819231072682953648591707798586968281311924037105622294663,212692057483963869696599878874252484744,4199393669582826097960979570826,4679299420635788317193889191300646741636845406781688598610744152738434956162695245829634129912262170276634764,993848156205877428237341806108847068824440280237318287,38332820853848377894452340255134898107489037572355592999819231072682953648591707636337594972412843687726805000336,307070978079099702552187046210858066095,194748527886597060954438363504550474099199276327089,2923872924840597328651607569360796778832050,334986226650931677965757479436548841651,220665883797433188340466011341791076533,1604452579020448685690954801581464742314041477198618808,329669314667782341148691582941773865161,3644646608061449744965485109451,29856945013238510939116907483537625,4753998062509238268276360880348,225985960004826032312846309133898260715,27586176758401172406582488152711404,8511596062154764362628864894396695929821081205181059151743213789901579855227040040630252132737273,12358966026938541713632423240168055296501873005062968189185,4679299420635788317193889191300646741636845406781688598610749268930802359838170924074173760259909909460656387,34400779250852296318503267751665927,212692056859965926832136617351583408394,40888108580347524619417272118100079619297518656824206762368889693823742837263833422232800794293373672619679785227,627198254737887125333605419937766894967440294335612022501678977213806158994250712242456064068506490085644,4679299420635788317193889191300646741636845406781688598610745980552118365305225652986690608444887726337138958,40891873363220617479515155763831055,199442100288525663355207428278827586805663373319851359725067805225489323551259318263324945,1633829685563602234205859252474966136537776537992608469781705496089178595672609041930514440466,7339766774710786916783191543544502056736043580381354837507871764745437522230652747454309772181006599233577235,40888108580347524619417272118100079619297518656824206762368889693823742848153534102219266861152163265459850944788,4991224191936953688893709975354013625402529132913111177046983605203093608064432790799902440799732125726253333,7339766774710786916783191543544502056736164908369482648949882170923959528946145479931096895173232929368285462,4991224191936953688893709975354013625402529132913111177046983605203169845271598206009829437759970466997575959,38332820853848377894452340255134898107489037747605119765450435717294078822442342793146287295835305949291840905496,3763492480380742175149576855833,1747805223165612392653747998189517231202586,4991224191936953688893709975354013625402529132913111177046983605203093608064432790824081547397758677332107547,40242826352383154432911458860179740,5159836853800137316764074811677,5278669425574825219746456314142,6770979117945249181903706990108433091460663564507697329067352544567421997116262417096344269827119644898599199,334955385490206921682266293191475852241285272836703901797325944371804101412073751365623751793612384530995899829166368,60127369418430766422287905124716560851496981732628594786691429998271472526973473890635467203169167598846444937505,492563410275784838531382518781678066495463274353693448492978027151587235034682894112496199515965053744632635987173666,60127369418430766422287905124716560851496981732628594786740481828200593985197646920090426708835464272155712266531,334955385490206921682266293191475852241285272836703901797325944371804101322865306779581067663720077281141167925338404,334955385490206921682266293191475852241285272836703901797325944371804101412073751365623751793612384531000298949419301,60127369418430766422287904627939766770224827483867717475481576185907611862741492209692964811017537407194392273190,492563410275784838531382518789138461469112679137668011866782417353177265141065597236053611838949904974921934972231975,334955385490206921682266293191475852241285272836703901797325944371804101412073751367652012576734215794465202346500392,492563410275784838531382518789138461469110869444561912606632841657718973853522071759191090448829101295514911158411561,1023633074103378841958686031983602624349503004688252757015745668250026597332188285278229397924704260563242,60127369418430766422287905125627253597303572930244374097489345586682237649868569546483720830604544554871514308907,492563410275784838531382514712082569381681786747844341559145170209637740904409009659129929268828348466173322352238892,40888108580347524619417272118100079619297518656824206762368889693824367372464932503830608878517191403036681019693,334955385490206921682266293191475852241285272836703901797325944371804101412073751365623751793612384530995899560730926,523346227616718025415975518867375659754329415749613042815967445870806477927743200019915046348249098767129039731794223,74559475514347272773097493259040251546602525814783119152710732382662222239371488587936632114231651697658729439537,3228126370077070462981610318575134907997428791232322168499390327651459479394888689135663035030517430104924090880386769202,285804709201811064169026026941120454963,35537247895951966520913191889477940,26611551471291587848570910898626869,24957435293893301885103542286693774407238484427670438220524254340925794876829378463887930994555201281442315210318271502983478,3479275619725248328994404160306048305324990775,4035079456979229408448356684866477030962673682274166791522985304296256681055231494540759643511247396484448438729249497400,44375954377106854479316054460156419621660413683193071742790093707983781367521099651851622884488845690708265502210547077194042,41657524977319447509379147341180510025884494831931,1664287923620950975713233509933789797460869917592789308,1676260545033900396875156731832351840745925584327811389,1676260545301552901382340618968583327043327390255227198,2218308390974365339195726718947370280687029989879995820152036230198285843156711461815601731283823111408004058716571366725034749043007,41649098503383251387765122303717956050696059373007066681767981673962530563155991375793311897798572886756540361333638003007809,19898984775755517012965080887455996599608794506822499471671477011107433815314963904561504374766466250525031380171884014898912628687610179,69726994941171829658781659293348923033736816767548301710588952556139977467361632836030850600861278532,154207973622649109478481197839203606853,13069553034742291292196923496931323401928383117491194405190,44045426392711730179840096806140034101746211341699170336489990204955075896409989824613564972228648479499016369812973803381063,112496354532402129203304231190930091179697918961329848215576904,921533980223490310388024151605154321805061816319459314676545626441,5498034083021036387710552481034869651649272125579722958609647104349142037988173302655324080057720761564512298000015532363,60127369418430766422287905124716560851496981732628594786691427005116119273284297409488929800221543343496596922701,2009098880077712182611919666799948358328658,1486422505625510940827396693403717146354006,397747368002151592428151129,212692057483963869696599867879135682908,334986226650931677965703436241020395869,5890275648857514786552187725674793794740355288914924539643593226163513277266256001686065452593464809799917918,55467860934207481298155167662968283885245755920447056519719752045095696476065023319519226948468610151680422551904,2814864261346811340001456716493312160276833,343618013054247860940617800219011162466,26043505326505768456881824881746276,721435216864186029564314239046673555992153818356162922,395289707478435967976068573344820760880313623594428867480856137442412579473979974354542053885030057449617307174281581,30830530399283614961624373072929134,10073764949217561276463053053252029625345275215256272726820308394663314202679462264565142317607953652739318151,2528945550636690764892710097158281899864375068044841719940262778185272253563283175430483942594296458584846513354368543157533846643081,1307903929350099311643972311578314675662891676842687326702758979331380138626120151596410184078,5659439476153755072756006740015248390023682292007409030712326811540903708816164105941317839273451005317694694182191473040,2902011111831505045450090534905467262804369,1238666614371245552347973372157560702782186804570715047699185951181582889140394381148999996078848938713493,4852200724706709028251167950409825938417186597785472765839407246300378747653098497553618340763583598044396942286548738459,1256584572308667986032432910402108257007159967745000613220308898182858001387118877390746016895224284029344,109644454167654028951516025482193194570375490671156265779270248234861185040580791305978301622922617251,388068582621497687231537583,30830500677841897014108343892353479,180784175838539060289296848475253907938,36997412994932236667391087615386090,5890275649405061741816508179640816927176374372508134345441985821696561545489269426690560796237894632448565745,9926981037794263518575051432561860351414966669146150135802300826551988087552496801531271386208664583166599677,492563410275784838531382514712082569381681786747844341559145292800301544115756610797448661681354195092537047496368639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1183562055416192918883035535893535183545287945582891690740336917244512058666737582370706478289900023605386328917310334019103677342859075578345294900986577242392742414103460032410638637572620462113413762326982330077560107620284486843109538497742217260216756770484456851092104666220691514173540626924694432069101402130131239583698172481120786970895508227543726025240485897078754181949327665868574452997034348564915163417419823079457503426769163408084532798373130060222093958850700515892395961766600036366152603622928892270818430434573783168068796866344704937454829679972395896755489273981455750248392724041613199135681647433670492649980838063017706301969107169864128321018283004030805336392183792190113887707443598024177993283185756277231438738835999472272723436821781454639073436999638851068361960131645989233947968368749482974420143541482228089717883403641356747965884227643342927817587719030744019164136790405051818231344145615284630631650442820604671407455625210537738421736459133965194486111766367492651711597201322270943043244987226544621706682264967667833516416883520039716942489038935267403826418025194567680461598695468154202259858606832989282351977230153233214273423921860694329824228794348336541048698921033061846732228438109048732698562877769362615086823048026505959883517063983692907625229307060850145594948983539102512852567399092638182130031512315005331830664089003059389086293787222608061170484756953412011653925326527530011310305222633062433604428697734858047000262311041999759969533872109432080501631808198200592184254232955216600775690659308948519728004329360932532429396277945026839472076998030422876702266678395451181100414567672641680905502398367710808675818263974833356599800432601939315846481747023521092325532388388389841895653179318274459275643352531598026887078056174695016374525535624443925700031149053034687884118219696087576850582309112085088035200898037498872340548212006725676248361220367811529105037637288485804190413765650197789926207891799324216987408001887423834638371113192711726854308203001697559155297558329407457385855942160237677998256599553137093358639267539241305661882082342623176563837392556070842469157083394862199961431059393871644829995044199531382069863367193164916135291349295071657081602441895210157844253447102620925655989177285252929569933224787645320106785539513375043339898685984957371086779143260146087322986343741430995941797990336526742164338465977287534218183814543273731977028171115709927506129162361318658903509150105586374051922780434118495717662533719736013680940814161376360871302943567857156669949413429877585200753447241094929358697506658395697952639772970065687683039494978912761040342948708582777567942891273556283644832382417015803750773138816728750929554830713546935164378639214432568164767313225060958104981675113478187028115942122472568565025225562971705387065333414083757600628940844604196738667103810003668650088370652503297955973244154978676402916670353111316735358003635627205373400470136394848943593489023353990330503679657406444433013922121285226744581316273843466621520121271622384847851838889244252493558475563928116080792586270268689920360111051033126530623198836418583615513494379223326987091429923651866734525757300077029731931923047767176627351608523759247521562585603235480772414630489988332789281808087446395753552619011529047510513816407434154780722482933109635724918447547761939539119705833811987496910692983193073859483379404668974465416150934625981)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [334986226650931675751265480666391519787,87771946919821423091794229762990179993105764272273953374715308366775076557051229710694082319732548141,42269215117471162128214846781694924,10714348990231995633521640713865839108975310607392140729834205996257397556073865221631979072627665,1131158866746710950241337804065216984241958643695998372900612603735915020654746331080763741511831141852119,9318686389029642881836388223280478967820598665241574384603,5659434560823334539260917907382626598796898295786848644313740915869427481939659045718912722906464319968919047918411949025,5084199737341459843591809005440099154267787211610490512309793616713354224050478276466266100377747573778965146941748519908,14317759063947273463624428474746132925394789356,75910786550899694987109458039997692576229658675200325528482343943376035714318893164516289005966956053263722587125,37684467564978082175661706593106659204145610364898676790025268210011836174307134940502828408156886078991202904639292238308351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18232738869945293927815179993695123413091801859917087704964806253121533543094017504970542289551814253635175913058927225483581447125295732489963102656754641698231678253974471365673831625518331741954120909384412509128878773167287275623111708729747010792511927993908400807613807562298238860936082478698214180903921363785591954208782621433281647004626245892248654322423191457279552358652326812350530346750416057653929424698726600247544840547679246138672682823503863927383059444869772826396071403780835782783014520996082650096925889603854845181339006175010966858433416072153455632197260621293807522117813540752761517303425466702589085510320233871865576687902598586332272314601068775709593337355632880767375104149094552953890744134021269552350095083504975952601851275079183724778213502701327399754866073676222615092728281264256772345887471170322632482373553440631304836605592179415926323461876223545266697431733693784145359369766870275559611429291318283905332376938890312167244754890969593214540395192904638352085258905660502422396928893015364918603251431655807693955983929721661657078006538826805054717051368019144337437389065718884443959506790956839123673734390396289855477720863584526532552149383324078285206595152346858590947750979104167833582533891241490760759463478362933952077835588389413448863287353486862087508278470859242793062181622995724816883800191197794648467244811411630437911261075958499624177984252845430643504071694965483841065364984121286726918762614210237201685891927002353386841402090886344794071096579545877300140721175570012568014309969111949415486321774965562420885912690025875889372684638273095565165754946942714799769372178535678849018724577159517413093628426806360980657307290194852833447615785060062272935080909726044267870969757455880640287853727865321180505395810733995383691257441696851645504846808422349694169593601303737487560820062852049446522730094491792670225334070399829136067773607860526121608553989123001581095115823790120734364388596063189008946601715648476856388892278449968665747779504981268285084453362475187682382709602598589333752970865756336686670258352364214697508380273833707335855942603911047800187787346376225243164775181344300143686417245632339453468661749085354571642360938102236198211715947632158531972902935468075692072058799569803014873866180759031604307309762891937664082674760036230253933007015907444828115062474745120481142242392568454239343603361840424638030625100136915728177546782483842343323377998718928550656229037334897535657056288338686197885557035518210123790599956236684805492123798482209823225078321649801627545988535545361217672539573905760652392889176148635214723201470262670544144325541759142408010554871165474406280909287607108642092876441208296664566355912633069353846855794441440034083798983514669248106039457119131549744940584673982364148934)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3179247645980662575742308885673,10714348990231995633521641707838649264475644019684675695150530310852925612818994186444391378429276,87771946919821423091794229762990179993105764272273953374715308366775076646182913867497127205998273902,87771946919821423091794229762990179993105764272273953374715308366775076646182913867407035421973128559,719027789234016323418597627724591241161935199638571711455896414407850122466815331903364490444482684233125,719027789234016323418597627724591241161935199638571672542684480434566167502219115496919014517512758994370,689609666462926608181931067241085902055469783854738545184381786701239673047667276553076950718023801996608024787133898,1111001164067118868945024737308329341979371165280599247833131075142763082436987738653261601344250905208268,26527443219770142399358774295869503083772903672131923368049054517435515667067932557614692573184234599454768527304274686879201,5013591342087140815105483217883616439203127229622831408087155681969005572465566933916274806926082879216077763639456671214,9101321536037837774399134617739049759042057921006948513094727033702816407298011286339769068909558945751868914,1536605083592052075187812276047295014944721385497940860504637333363864471499036661388375488611593148811195403645910930680947640903023262817166847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 42561326692111032271924682768469878818406240378872375193684982662321996623879508322760350707238234117620607881122057476405717212775355181173889111003324485729267036499769309485628000071164087895951293706403571782294128575317870674563499510143527164150306178032777101563646297768204881130595403883354729935567904917994574060769751443118059580351990550665773615263255491570517948893991150695506344534130305020736396754602226851518462323717478396790124083137596769672256229876720308681491765701210382179320337133417658859932906995852443060936430436512708521261437837873808497291172330743458562204814910977857649473255484612749875601370201992856970383574314701019784936310312687592778297360136693419131436410895051278226718735048576421811980440981691369281035154272671631081600801751539075881003686281590165914060651692858880906456238536718885746316756105481791724081085496761898079019375665146749706375723984369771977304358510235395444606553607603566802437172043617747034547655115128627377295262737648321504368284308134149306292693785084881069760007850319148800287369960410287321022086253929258706359858768584018846194031943156530083460446157201679739086446873269531309356009590406077158922289830776954839362566549476965272075596635213737187183761619973939692418394367704238657652389254197824427180608014115430839722345687810586993022796454318491547975028695359822887779166078356666059702713512257265204125652529817893611723460038310639307313565977580631224331025193595784966491240499892444033908707354101772154310456632149741463663113912792658930371448360176316631660126445263195104551153972974326489927804010798056798244647937062680981162767342062074734830067713990399707694134992921696393346664707529785633214712641717411007822254340176931509753507803307249550877289352749269769710259500868390474037795737714032523372330248330182480279994595412987029555999252239204717289298403730813378057377718542985853072837139091646098430783012486566453542680829143511475513666484125783064091760066850123362236127239638235169323328738627196768147336096531894295415666640144816840531035097693513075549814870049344087003063738164014788626819808219604688638794471735113982568701035047757072660401310873574772367047180207146695585992188801984044227878994583243335488706629865533144985657236894681512980816603909974645256962520281657530597468218579051155324748683506493951437175636320508318605181235483676390760550045966645942917512207686731657198737686287854840912115721674453988198870612666911810471708570854731028911255689550188478745695594373596996948404712860251769263609702526748863423352741964564613648756440235457014794635134804525875111536044304717056088026795254458745072921288949540667593856500601979261869086530086957569438242917864656982254764312915696255523902208)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1307903929471679154482622157454326063107337720628923428934839599013839678116348049759311865756,37159860451947081091712515110774685,34401264526974473646414918148335519,10981347369722109393821018427137033123300648672686722326077586196099152108851703400487339274905522,38332820853848377894452340255134898107489037572355592999819231072682953648580408711565877301140746064637710149555,11419370059213562200979112585139980305546553268,898227600810944095355288179388325896938672865153025714483450163006287076005008792137075705724761024866229,6037059560828426298188244303611765270405762767971235948023843926094085125876281981263149273583430639663818685,40242836255903469112285819234068414,200605775007969141453735516523930830495473039321026,1388517565233986653698966164963379159738308,157130338400843564443795387540773098955725361031130,89959197652763520154181782955106575346078913926649629295227586127750553927110498181588695195035215856,93181836463240932520675331510131761846480610437107,736946020711278551687919356230690214265685132152797051105715371686880743452812504534073523054604221261822,736946020711278551687919356230690214265685130344869142689057728513572121400758591666542896216274022541311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 46345893984363681192773219125307127158313844156634342436127791315982623492997382656070256855429874255959662542198826893075940478562375190933326430938909208936122696693425896698839556828354368092149987370432207142454194099950949522033247091298932454136200975489813651955574194742230116107348670690183068717485780973634072195830350514786497558277170765497013273379055039840169483150999820126147216180680823583510217643893667342527532032166858541633330660435643892870386012667578508817170642786591591197888925674987081654450542937202050069487785079460751254452025554672822261724808032696845986733831315069667883386647547840499762356722200404982311584212673000385646758138729639368857621933411912426312739863263945524724409974163016044923800168267526129613712370157052000914056991420743131149591709262855598676890465065962289702474532484699773196573014427374515698353331707072249878485369442207132701391059596635464057023432882405207484929517550888094051550813159736029336044091333350585685463576210948118823851827781869213465827337760222428440410390081204950780954664429182575483097277632102099968096767574416062140103614729745139773184573087232157001596509533602433348928792527032493216651770291941322813522906110632787827243854667941110465746005984572254735846382462059030782430311857376018824532265420375217356250048680803201860771664342621361490763450434008416532151376202809641991707932521628193059277117017919578178498347334472813445074036914509490955284224480821300549054398897378460154543763669054821625571069034353158591977933068105698235287522599255756731099261891334816870629265598389576220579454524116156961264157209525051770635470258016418379212753199831599611401681962917675551010056975740911108611564076856360841552478039650520667232342512334434880765244783074170060897318218286856089018527994922482750223052280895556488854481616373704415429019876221163546480346239690698620609650090790547256137825726552465672565683511058429742475102828741078021147601660278781067278171890222950400167079263815234261870377755495097858411538813164712585717679324575529208568820866556321668481563764521365939550886774364096940294569083003923889800263648140312896750112468093181785613810902433046421955459043017981999521925569103130899640594819819949654427615141636752798188356757968252523776215814078472355736047118207714965021950265158656583179661966481920364027742956831486428864249427764941795739381822859426743043634924140943819549998005114070411330987769950728318603483009843586117865422224589844179256487966050009343525927619310094250448818311142291138080890764719492876605454992974203391043218427890552027482766821675337234324054547950145704393115181186904692104730214096951458255448249163802361831464771666874445629526144573550941444698712048391603748144843184619304811054900039290869130516774313655373539053309)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69726928122316737284926239466175469142394132859354064843887612915165943587859414115826750040001587403,34400779250852296318503270167587027,38944762048520955777485351886530772,1077386947915617615058161654169828439703158850576401370179231367239226945437610412428426478960747298793689,2384766726542408392193880989222294662060616598469852874570475093244779074950752211414401410720743751647141342294125181799007699183837,285804709201802601688288722337874258143,33055370911573847314008937962392780595778242571319516920649135448466555549747763508451846985923857797917053467002064437618912,38332820853850018399379971237561001701139546754558304024712312019281009293266700306854421962393432253438743390433,60127369418430766422287905125263003180011248729446974989959950757463552635992175791981693018516621278144777791733,7339766774710786916783191543544502057067502652908764012035319252403191857454589424496329373838762348069890317,1604378042972228042581206238733214829042679740347591011,656327998529549392757417214008272202338966896261262451656013581230567036515661291069805587898256689305875786535905638,4679299420635788317193889191300646741636845406781688598610745980552156477596638795697167686498187064826243431,38332820853848377894452340255134898107489037572360529915299313432004202165852610947093459037643941707364505332072,38332820853848377894452340255134898107489037572355592999819216099233259117326663213978978184337676634083272272233,38332820853848377894452340255134898107489037572355592999819231072683399679832556878353874404855760243940674087274,4714342874379803979978128140651,38332820853848377894452340255134898107489037572355592999819231072683399668942856198337684478870105763582002178412,38332820853848377894452340255134898107489037572360529915299313432004202165852610784794564497739530035906979408237,571203542558079628563707176672442229203716480320030346510101229117529584941103753222812202980489266571630,77713256278241229632724327875756884208548221023685269570561454415692350775801224635706260755929218240770350360943,78314483179431330939064034908534954487556395756205799457462520904404596286230564397232967699515719028746525714800,79967857157704109531498229248674647754828876270637256646440453748363271439911248741431411794378596195681007937905,78915710080621432245403741941313024766564570488726329344363587393116841796659904158759674643102219816722701068658,9853441257835905293508650273394437939891246909947255737923191754610803004159718502562125605694091729234405747,9706657346412540716765557736095104375680266750640485746003986068890039940090055474845644418295043685294909812,9780049302124223005137104004744771157785756830293870741963588911750421472124886988703885011994567707264657781,9559873434989176140022465198795770811469286591333715754084780383169276876020392447129163230895995641355413878,314022468434725911711353571370065085296550195792777461066131975670905789123655087302614338363562605667372894987069816,38332820853848377894452340255134898107489037572355592999819225086738559187291594367318196384964746720553728059769,38332820853848377894452340255134898107489037572355592999819216099233259117326662645992277490880630122022780905850,38332820853848377894452340255134898107489037572360529915299313432004202165852610947093455410276096976727681640827,655096685835912065282033494005142714407558154409060406447640197106594477665031692343464198418069117516802051522275708,80118163883001634858083156006869165324580919953767389118165720365059452699665684295898572925899833912314904553853,4679299420635788317193889191300646741636845406782291249426185721680200459698804987813360639025349452766488958,4679299420635788317193889191300646741636845406782291249426185721680200459698804958102801762337679691701397887,38332820853848377894452340255134898107489037572360529915299313437120394533261602929096762156151794281596055562624,249128116522294090354334462590682164472097708077554651300289727166606635081111569212215657744393167401548362225781114020732971393,4679299420635788317193889191300646741636845406782291249426185721680200459698804987825452849060855299709184386,38332820853848377894452340255134898107489037572360529915299313432004202165852610216807867433716399634929231702403,38332820853848377894452340255134898107489037572355592999819231072682953648586391454491485641669164756026532145540,2572472061417274668739408456663573178749339203934101650264219999172232322026060869848928585294466772682617587036409932165,4679299420635788317193889191300646741636845406781688598610749268930840472128204753988043364206361736594434438,571203542558079628563707176672442229203716480320030346510101229117529584941103745967633737627047154526599,4679299420635788317193889191300646741636845406782291249426185721680200459698805017537222717729596526462871944,38332820853848377894452340255134898107489037572355592999819216099233259117325333580245865885235062314038999493001,4679299420635788317193889312791571203543038051465287770762012438166981885117407844266949251241591110459566474,2572472061417274668739408456663573178749339203934101650264219798084297431767365424043426736336280389885424463846962211211,314022468434725911711353571370065085296550195792777461066131975649951873837195848606343430345140810045125914452404620,2572472061417274668739408456663573178749339203934101650264220400931326172055902134739522885923890832464086146941670500749,38332820853848377894452340255134898107489037572355592999819216099233259013869523122421397807180015509028361841038,1408582106355059155805608702450321951014930751541259900609902812362318367094458455322124844513961930099040358169811116259523797743030568048765327,2429048211090896484202152269330239431873257156956264177423041718458353839337881154061795437029220239588335526134285211354547005532560,38332820853848377894452340255134898107489037572355592999819225086372247141206708615165516185195793535306039404945,1191613929833533011846217948923627253693772498825747618771202172994293256143152426391915459462722417174930,38332820853848377894452340255134898107489037572355592999819231072683265875361365694614994964744266812631076153747,38332820853848377894452340255134898107489037572355592999819231072683355067452459136843780755922987641479985473940,38332820853848377894452340255134898107489037572355592999819216099233259117326663213969071034589477480801335617941,4679299420635788317193889191300646741636845406782291249426185721680200459698805047244156587899916463126981014,5376638963954068625468761817155765881560816814172262003966063257440805163135405233968799494703560840910474443469298444695,4679299420635788317193889191300646741636845406782291249426185721680200459698805047238111958549637340074191256,826535536858550925525354857190970836467792297571005612849898080959103036702138149500955859632829648447897,91052823015155026116368034068665386028755498642096235513440471421649230575312841332798168415799978394,18172382338862000969649907911283663502428053472063696671816520962718255293985342703071397982946681024980873792850633295283903991440845218,4045167602479463667697793267293484222819604459952102377803336693079238397864954756385492083970449689181126264232008067523,898207642148088606969878637208078813807167076035772346274987886819796158201149624444012885191949866346988,32535510702995519995980493235890674,32535520613767027833441615659051508,33139142735065343345572067275079269554980062296260317764325547921391336425655549581421673003597537714552079415084801434167806,5159885212014090053774891067903]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 102149069275138727794831072053499684430968489319825441695670899221823388446529038237766335425058525558789384542172201525242342525985333970246143747682314188487608063321035713835764239310130596277395420915688474986925464304748165253082087041669415176365133897821612358237597200985548673013524498019138591380575671501618656705611703986809643230583198082293308533072942069896334852290758345664307671731375487681381033513308232271707086081042923099535848255419209471893177694459344178531498447410017632763797742524305168700892818416656949317425111850371899543671898176096496887234341931985053938527304022852837399866677566605178135533138208186171737885769851051862450842086357675577717551696076001858714299672415732370731246093388904761966280012536597524854289868672800580018934861319758036933475613961656306779041555073610755778322253059493631077227600376886457174196159638080986626022511010285900640497566150360290794299668162190338365229741061727173318655259464435281417177104445724130350569445712699070593642202336041193475970078863494722104147912712976303958304062267913259391528922142510502011291454651010128404360470228271695626806559402150375692931999271009512384193846503271505476918097865585167219482576495343368812702106586989901281200913525095095600633913489564624373190328060541901582843119356955092463996345853241598171188889379955703376897252164814662912230602060134541746794721211047720150094685562341810407821651749327863545025897607738978992670606491804054135444721275560954380843286951955911685254976608357845531966812548116818483055981546794809165837279764242942725117168411002371067998982309888851968986038279086541515776357614109290894228730952673069505706176398988876814402289407256220151107620032532004910988148690379882894806838634748628599031988724086889385151716878085162284455286167873041929285814148845727944281793182472241803474563530958014751812636109799509069058531298712984784199450355481946759733820615858359294716383492141185358210075794068609480990180393795130055705600961589613673590483798378126968734718835408837048753930337479133673264070793257562809880158658246890907913790842701533497275077603935884213727617505100845188123187902313091494944892342938164605946653034334466314147810456976672976125105218480627248401816157865820813946006583755995748968870359092914533821457586977861119064849137918689302704987751670481433763116369104768050864667151742989875277162950574755966141709238728210485609412108698351828944975693694102329249585690030160351349649825983946490839083018942255871416543571616072436829008058384111085726290884490355283252399745831973626915519895066915561706628130039668171357870283853483788954811160893916217367504808822743624345892251475944646331136980490194953441390475892366554637264035644822861811947365784094809817483498207574540620262265754329175438520899648078097671602844724215846062247462848148186267907820257950147884090385488222648142529618730176989255719225621409142252681473760830159099791957157079044038081178815086906127758097546909495289089389865327107262436722783254043628442085770446345237535305815745029608428183834141546021861)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [38332820853848377894452340255134898107489037572355592999819231072682953648591707879726510216232888759697167985219,281816538773337057115110561193148197444,285799435537612702230394084892914166642,314022468434725911711353571370065085296550195792737017854519140947422410489398738726903643299037815169354665807686515,1633829685685196928285573467599826568875572663615473229036622070910540686078481922748655446900,38332820853848377894452340255134898107489037572355592999819231072682953648580408711565877301140872187417509079925,1036612980814614260586288507353759302559533583758391895235331552389711870994166102966762599986727806846130677220009926141044560611756908243692406,330047522103732358644607864,1211817838918964289838777420934307308741821150445500743949192174954938303961259382714914003016722159872892,5009572180317327326082689629993269534888663251803909945404450302857479232347013281334794401828201141507304325,611520041609481721311840398256400185660266315041973389232104995904560191767845703587127664476971195280272,27436576746226838908593584752268116883303179412283493177262406647859042755628537776249719762273245710032816483193883359030271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2482074038536497261386663064215505340427750194808393181436970051617230758715279900486521369597035696395026813545386436050634442924702680591700849261992479541077764442009866360910751614414305161861326180187229022101285037866382380844095144236924614611768400112577774923312195420669222880627736925788848296501333689248987514833928380107641496915367248272846241868020594290332631998256101435659705889520933609904482179339562384850357003401765713025486362324928439188454980016273902308861550987249541643666290218180849368835742617175198703249839420364395176537366897813968507714072103079342434279083838676820252133167711047694115600130766396109513756455828093008542491537246755218505494804403168441109167743466390277108288626772611493235204344366984489679033469324089495214389756210062613435624201623573677320390880108516493661294588056973940726237808357289455389686423772533399725000793072960989881942270503343075901545013261674797879358885582608143109449164707900430349581156042256161967843970013620708753045802984701400093718387888492489776169002162581990709784136007609567886277676265771089707323670933927349034725584844847236954349640146283353684357435286155968628188914354053708485401991442229742532814424864441964525628286775487841138746053919736510378436584150423095168037410482131414431445464472849072944082371618835848808044382140828665590280287064407627665242543271239716725789319043136529214978586463363121768068810712532819120434749317809817213514485566562194905524076387286649051397758188516517262060683012872124978271614723319269652367892444685738223570740480007099653548389109633285551616264829470091612527853610747834840869533501946835840183511720052553138959575065158854444770328737943580193071079921982536603543734982080420573366584607799052690679155713356434486134779628795455593505588101143895530412130246060971449144535238575713654775414519105895719620705232117351711056545529288555254801127451943623094560594296982151431723979068257653330418332807067827835240141482280208630504838111393884612119671736035951769300100511061058094828772058073528031854196220489490880107628979343011924436834778814672348708622473402798355548584517097010624146432569736092148546763326375975584877066857852569324148705047165064438225042614979585029615956264699163112667614802588675848170742193640413221716901752425177815939414019496038253751424226533606898500055831836554533173116625504240790308918981952600770948637393516067844544940812848083182963506269122601888607685197479870806671497365099922259788969773123138594046802624589174316386005344608307801731401358919752591347182001862274682788289108915757234726830241065231545147812919195242230561477765975817350936354850150485613083118036582812165286044248814393268521559252502582310432433683748867280562058354589482285767005004377815400213065806124354462171776777313661894536989221986241)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [330042799737249488999394335,38332820853849744993039381319335129770813295683853446725290365833642290014795310825761863090627917705842975157382,611520041609481721311840398256400185781594303170054577396832634810088832405661246777145514242119255043428,611520041609481721311840398256400185660266315041973389232104995828322984602242302594314678494561665396195,1209536809218593556137702405774325193411477175234621145988234361712321185020368237701645518421275327966715,355404762512764777110635982832494699003230672148356211648146156828104049501579783500910453741889686646959230898956934554469903871]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 344564959222064331206828778608989699634568287241883513681002971083538467922067162707568801983644796780766559258250193443301813833161779008248802204595539102938623467437113998661988815434462218921014558157118665152442046329115893072018884470014798992914728083666851900216832374592046746987612035516862303446449687021721908966312012973299292284138096587703230337433871621602537138038300018163647113831337064985327929929365266851151190293891537514732556268224246511812196606336361284823771602383891223407279195960857526404230560513080849960961667995121323883400684787467171301135265728167213435839290572176512261640761860770377652253036060474383434624517849162289717422974868147322329525874757552655709039490804138228179624846284607130039198014894578377480652026304442136905718591271037754603722129876602439670126400827878441457494154303349631396210598617592392217880033092303361249147537639871459275665660688386316942430272504222230511022767893280381147598829929519880341732914282050686529835288144504645251972902108420604475452984926878798043592492700050787693691457022291969157582235675854670229383213477063096409440173103742731086936069379945115177047266728409926581065597444081811404600080058996148779739930844228920158538816413408812532132530142531565323290137249529427636056108929271997412415871437254767256561914588112994892045714520744126211103032728313437987712999075839288980790064070704715980950226750672377477801995441139682417635583956101313943908647232983772148605478921336480492890741514546583468832420016150942511280623342630418709460794335067974782037725079059362540918961198421690362194567472978793130884303377549025945192107102723564630391950845358138730031894642180775559264915160810009072807934533366160570794817774462799667378170558660787961218988171105449137614209802791067762878548041410254962697714012978061501203280078551230087960506885360831879226429902135103311962694454776289255086970659247217146728608484721553113475302713618421078959234716250791940115168038789882206521313690032523383869148567373971064047140444170732449450276354720960580960506594362403741728837747549135525336962878393176951625588034476718427826986297223715291752065490752422841800987477940165029832298946720587222226973975624259939710864001250938627550791424946147464819542917938839244797937406168555359118664823392957345347391267130456185259452321274266871383611657554076824487342159556856676052257543010370882429890608290886045273917134972815425011729734968670839421083498354527491165861911213628458788218024122819865245850268579673592886977404228553573235772558949989435208200652986896340099661678748863419667657664666407583232910884947310340436249744077292637982715748988512958022894405668619912767299901222050674032036614307519425849548443879004733189032161573307712528414298379683455098992791908599011362361948)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13364980504385576015721542045759506945040971022011119316557,314022468434725911711353571370065085296550195792737017854519140947422045024786425207051599811686763008006305800630152,1112348475743568490200851371367025759646396754836993548873770115875819073339067725965705719689,172635677713451532995334905564113691114992691032333726899953454979945967214193931614251468560173529942623717794792538300475355029,314022468434725911711353571370065085296550195792737017854519140947418756289263270950719571691381153047170684779868054,829430722490882611886499883763293505872525894468464963769014824857,175401428183083482408301623105602656685133379579802,4679299420636255592893909422335821282721940233638763418673836051706600169795360758147788167141601615479418797,38332820853852205816986905987775047948058134272640761798013653803015938751356817499443401563134025185325278670797,38332820853852205816986905987775114652444270695931488717890533973510755093519462061224255658746811425397175070719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 23751473977076613925451971926893687990307433366892362554687828080919609424359313202401133649057991903264971933340240337316063572109135129776312821561506125913016837749114383550678082001627641025956825952210818528303807521099189543755314076511464411527993696429284012799035481892654053411038435556941826648882120175802323854106258028120097547447893290059725771656534817411466376777648742229079464318775291572954657777234922322826446740946719682335056127285645877267015389072405572139346610693296931820455755712894068082186008045753030063166624842740540858287033622751246969551274522342961469066542406706096110614513267937235670591731920693154351262610519754252274199437907652570965066869981068734290893612015186109502738098591583651157918945075274909492548695993656716058238155260307658801371592898129134082187184038837301342272219364214611489019880564428841172719643442352657419275744789122421726785027865950833557099501057927492380370647451663726670972442923381029441731720261016652550733805860434158140337291229740978115561496222789501796753313449509599901628712494941433163303450000270398953030818273332263527416826063115935000400932651570632883614643469088932129316708067000025261206620042084024551009611611820065051939273999442784468602519172685420828566726946134820990918140571337143930037923550505818567373868095029846703058876674853493246116993737502931561331705738593551704907604684602136062450709058950897066008768548174041231865978921926970439454335172641669803607452624223596180828473838906192761413263956930270274934302746587107423798044564562758990275481193899500159840282322736317040698655061667076904899485678231603213928268413659096734675950415086551863673561982049227037902643664061180209266066791126547238406857653639424351601864662026887617673713945491308497571465341702145687183215873922643188216771215862735502632800769345133908186224255522362504071284458719527834892360819904233421599704832911475400316040164942022614742082990170316018834860773445562168859110280382469702255608158084196424230322612058807720118987460197199211166226861251527668158973795136457324103054479601839284183606050787267097688686137561658086408163090422807130869109217814577087638363453785812140907596829656650569091153974431174621979997823260809590338392061062062229654795601598288785623344341669477907878157383507251093484724670451064861317174272783974217361887074745563802715560314083739944975418441890317526636802280068331431798574248603986789581488105478464826783187523183060784066939091063923561188950434383037042103427596905152003350545516582768324952287441125000089922263205477037713060881929435949352640110630771854238770421041289035121277728076575454944388399042637064905115939431413346101256353854504117871491597395940731110142503566415888248558815583459489853114457012912718213413377737782342016122581149548577)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820853848377894452340255134898107489037747605119765450435715466354347461168602488627090601584139561911562543,4679299420635788317201846909532950679508480575606096584781127046921484039497737964772844519088801228909556016,571203542558079628564678577823846187035615042855241547587478707284318747501361630250402228604402258784561,4679299420635788317193889191300646741636845428174453096368461391048138958430318403194697270109683079926886707,38332820853848377894452340255134898107489037747605119765450435715466354347461168602488627090601584143961031815477,571203542558079628564678577823846187156943030983052989597884885806325462994094107037525220830732393492791,314022468434725911711887604800667090669842209794991261507267380386735196997441219218500997259949054336059967579205944,571203542558079628563707176672442229203716482931451793990290697225666903055263649469066192336973054718265,38332820853848377894452340255134898107489037747605119765450435715466354347461170630749410212432847608864428896570,9101173711791161894738305007128952359390744149094416881518250572428102902194114957568883754342565140259516731,4679299420635788317201847820225696486099678191385407382696715457686606934593393813026471954465757253978927420,4679299420635788317193889191300646741636845428174453096368461391672663269828720014536714635137820656756961597,571203542558079628563707176672442229203716482931451793990290697149429695889848463721175830125183389249854,38332820853848377894452340255134898107489037747605119765450435715466354347461168602488627090601584139561643127103,314022468434737110982978611770977322508380978505052725080059701494771653917127931938779011032034865849732521831543104,2572472061417274668739408456663573178749339203934101650264222610740871216809622084177165726363186093827423261302217355666,1039013191181001509111514971697182916557144520058128046935942708322574331393340737410065084890,38332820853848377894452340255134898107489037572355592999819216099233259106426992431380188969084991456475284091355,3712298222218365823542095163325699634434248627387801577155138957002857848749039379745770771971636501190026693305507623388,2572472061417274668739408456663573178749339203934101650264222811485530100166596252517883366166951080233811798791643312607,4679299420635788317193889191300646741636845406781688598610745980552172811150251000773639730336884927846527457,2024940593019823562769400824634756198033888259172290566572880869947461476826652516070507786722,1113254032313645371226824857736607500908630656886701934536771939618155053995611733739862860645908414050790,38332820853848377894452340255134898107489037747605119765450435715466265139027880997857800667075653754756020679146,285798867560817948119501159425673474539,38944762048523317050809772762214892,21073691127130314086349072453853714897038109758591536449679649870737718927383392198468221818744334482648002397617835112247794,16020941782598006619471773759103630299191738067414484920487711805286252744055273052907687813165556,135891462865050172043986053113003384158490670615868764167957916473759197638691124259456652166821949946,314022468434725911711353571370065085296550195792737017854519140947418756289263270951125249598851570452997692465459707,16588313339014498345256709341462843765145128820782649529113586053510458244221507177256742333559293,4679299420635788317193889191300646741636845406782291249426185721680200459698804958102799696176222855187509758,172635677713451532995078013558685626206737094726681892609757292721679474809177034380338582991695745398529479393953138543064887807]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 28570741864874776107586539091536242916994011446460904458803051145016339992345950805868723957754048877008044040436541043363842047142175298600823869116871574075074787551118529339804586219242039814719435774236045928819528589295017649799703377266589905640981134725461845697321809080370260733811302789601652383589070831995897890502152536505003219244196448035654223067638673442032885497533948086983090328887092816317219808253268548411262604185261031705124130976059259806998660931613762769934033691994495195921110817471946382148625844389626803535655644629464297973466709130834444680742898223308549344826696780824556666880739461812123553925556244166453421381719572599375877550662448069243128364426569607561228617671879145333867376801968904094172288469352530005305593009169287955217082326012606342707431463237839556038038495764820801144382229225820416105254302802366357444607893931113304535255973931318764107180855979224979125315123566306586290448409056607580321353830508907602829307185985560009904136009716558687478352459029861534460565507476580164858890449142663322868892474539024489073234086116875576867779748714768413066607072868372363042597651763801189300552084842804615239876428065366187872349134447242252169132718156782747711425378722005228274022888694711848704055639427145433381652895669782315255540974222991009509501519724197358016101311374004496776099271960015773787563905699578915918820116946458474856677632437317798253056154042122558947737970895676459585849883966520644301906713469444232442509833785655878179238865668499549441620535046168478764855193204581153616189965882560605081460426207951775945594209231102623066336248501613262887738718036986768856553993651252801636096288528239576884059319713527513797375688045237012834568865200193938346376194698724537626666391611719120797179797620098702352531424365047378801471034463845347691965229689947512798654482455893142512019396312657075038361520772884943502343110071320545439109108582420700297306181907724633076260410845703342576654942311698617036206819964474390514161388332198726618870259288101719663540973717042557081143155671788726459918836003822287399672551196398803086016163518012439004972422735495337628160949568431495778577572397401700206295404656077395723683796112377812659448843522094938728180760510598131769545722157788766429304697290692162853230224249223661355950436869220830146464517537812357057550171619153864784499945779289149877564591871267739987519872671579051429677407588947789917670608796290643584623748496539430377795956970341693862908043165979479476108699504604015534886420953643198759356644303322811918889895292078789620219616525477898780642704418771102994132006702751118313545721185685796280187200276803573421977787905066131626519952554079771506555761883185781033027453359810755190093661614761950871263596078468401392735890177715221736814350274464738967482261243660052652510271480128762234622348016274455407811947178830992981927709344749178708763081249218048861750)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1414231471828594958295679087072752649885590286466544425061643092663991748747735457888105189211289689482928088440610927468664649265668,17022185705685933220594439189897800991031933972939982930863673609157819236190926722523590029324805,139445745300979165610916928787301590505689985087716325468529604492806691678244512044753246899599946349,123562539094881661533034616363115862757277235810646841171191240824752829245314867261719863977362371906044162586389001758794680843048625222390,140914395382511031741242093691549922039,571203542558136669054432302532132809623184625895425602534806857965921881598397052465631089608420283757308,571203542558136669054432302532132809623187919515937175493043324395040673666264332436728088845407452508928,15577653234929713199536579652268812,75909575570186788254683543352968101552541957479024498851686387204014037390123381010621940273855439231772071670545,8511596062155614295120454715234486855803563505458892872102119983234735507611702440184709828948754,4697656369090224592450999868856516990135981778697581036588407624662489767857441032505658638786426644788785939,4697656369090224592450004918826845334129609811435122450377518574525573362980577139887436265847195959849759508,571203542558136671043725248171279378244718557607777857100910082553614100778625222745231710475404303250198,69726994941178792609183630680191993362205154528250195621300211745047644986549361214706874296467305239,571203542558136666567694570271378309974272074677382527498057740792929875007239147050135601586416010769176,4697656369090224592449507595590436452113151600658877445079902777370454420284310248490156627245375338812912410,69726994941178792305626778598574332911143138937730750996703288275586742731723946464231713414290977564,69726994941178792305626778597580360100988643063204750739142271234429905460151628508382563533496365853,4697656369090224592446523656171977732260219307169996520039300040465670333979667464628797670263300138559714079,38332820853849744993039381319699446892491756186628395170360026845574265967649154902186512204015192566098781385504,571203542558079628563707176672442229203716480320030346510101229117529584941103753221188565238431608845090,1075147476780135139603916577391984045405569321967774806113923496932485159395967460327271882052482199827427,8511596062155614295120456592630829398688133800978405666807438007643374216478035853246294852219876,1142339819045469265920639845817179005023720775496045700002583004911450753396042420818819567463173973980133,8511596062154764362636102893960323255775648018393902714818620636047327021338882567611771812688870,76661109201158552713752626791436333191857755441132889562293228498015721361551509512768975146059816588243770651625,38332820853848377894452340255134898107489037747605119765450435715466354347461168602488623463824251409658093351916,131243555083042870226712776062331122410175378728149382750881015730935513681202240183815027825945195501,571203542558079628563707176678776044714527149594751503058120058040667419055614813160847757734832064541679,571203542558136671541048484581067014372906022129863215324507053918493210663683221226547162115435592266737,11988923001922719311047494453589644097212671997861181904581191489375008197356074592477893748000504427831074580539855498095001060817832015811355718655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 74452353689677634473529982784150402528640168970324188077377138380002331336084524836455011037645415775706924651245812506279337008271456388050474293141902128752779017009110079715666114541906515543775518775621308508685777993135147342230544974392704513496830778985196267042997304393389823265523746140078994177155214920820883746228940300867873047083040497369921050817475217038634277841432273165439583638428146215149693723184349010764516816508532067719579314692721895258395010028642166533533928778952724706243727576261576469815291561648597539629428319306379203053897673145682999996314342204910219796364740762370559142969355332713025430467057255972193442526696566412523336985604597057353676768010299224153366754912022005470392410652262083647485789136265118296261467373079341641229841893843037105231102061615669073804646584348727375509813216136759665062822373579969880336864250218938844360836417388006858637865847200059156375022752762044600861805772813149798426413923347488319818595111161085520056364792434645559222096942986087069025062060648786038683862305327530784141382814547499315619247117285585963290755963322996136433888681224213052675449810450004335287522397471505476593593073035040237894606308434791449563732162014698774718720495485045665018975291450587303045509738849230304211286126205180206921103738151266153494054767158745029412102821268991762294696458388591788526987816493154027508200914419910443446232554388866303832716204018688405160332757407602918487912080051958351248514500142075863775259647820969106220917988432064416046296300767454577673447231088652131759012013396628466023772092090105920247681330004063743777613685610361622215137318179146889332691158576089907037022025926435862119079512666531151983396791284865094449692691014292383868878884025519663303244549401403268339127243570952632701853082769854981105033964428507992261882409023548567746967045346776076239387128993530219989485279493598911113542066661606842648746641888264015850742101897299938752285253087723160230278704832384966859825601197103902171780302871617083133123715633507196524090389569896451398020192366145393099206360506616187828261253924440918197487240616990012516559019719691432623221371650508564714803779938478867791431196714257210413818704576703667340924476040307246001062705849683356813638997145068673658955814951252276660675624214053940738374180699915293062029849839498324808287342096260088181379383728213913330614819677934155602946590451399498563829228375362957316012110473717301280909151964583508592168923833247639742049939519698209713777496956444849890746933543130216641607574410836100659960297332231410200159903425983676736679294372777667451722420799797705562100759436805653052502639178841271314662281647340165969607106731788077005088708909255477211800296370473882986874851500212794385334984906573111681911830291085748680963175221725385035575283713318418476397175844822517619107621474351842070053202540220064143538407807056001300693642810496321647079341139560446)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [314022468434725911711353571370065085296550195792777461066131975649951873837195848605450964697617809131980030650463254,69726994941171829658781651150723662239878085454089761642004850734798557666416025352507747141568017454,8511596062154764362628864894491077135719763481534015030055596663035576776913990187434340071355446,1039013191181001509113392246703509949907326773652667397859009409963004676536344943998938494008,2572472061417274668739408456663573178749339203934101650264222610740874209965287553751616173195907906698709094605418247376,1131140821727913443068914761438490473516910634220485747739310508487528296458585714538463222440169450878168,1414231471828594958295679087072752649885590280000978064259131742070372881718098515698050068081726396121517857234736487058434299114713,1039013191181001509109968859179284171120737447054180568575431942947105540733281227270850196821,69726994941174813719735486734063673264757617669998446759054188120919429566539925098838041541306594648,561516921119475178519969360812344842731906482995654570285704555014143765246688410045210831801487558068489933964817753,8511596062154764362644244525234822050766367853277326083339553681844129873497906928987328204617051,8511596062154764362644244525234822050766367853282441606690045255712714558888674483360198761231708,8511596062154764362651481530812154312980341039840369077580383055885732408750373027987822775219549,69726994941174813841167143739236109446073031739818465376624281034419003145078759530271077747002553694,571203542558087777704262468498370755368403839285281176905351505844709683883977684588083096976866230252895,16020941782598006619471772765130820143691404655121949955171387489554701774369386911090468825707872,676029001627746632363556742210964430887513362799085367696756469350532060960231243258855316764507434576336596972451169,1142339545505621328663885179186810652367026872183373499155817985399211546369632765482771946572041628530018,83575218564844717870215487902951801466590490338545944856422265821269768723617536387593345477483331136525476935011,68544546035092184777801555055813403485514876747997839763482446051892110460158567080818526084649921587043828348261,139445745300979165185958108612923356242057692970071564640503108450151171404410547414367934510960588134,4679299420635955199345628088177002210632895548549653360941277846464208044446932475722373816767966947351573864,210377887072838490646852970,1077387221522312943814474019680694120958189762455729290527131331203890423195365788037072643781108055520619,137805307257391905999830269173304542727990040653229812006680922501553314776401177750209812970021696876,1128901077052554496437347408483443337799038208763944367938734090501333057160472188137526421881765752845677,68544546035092184877925947364788070227185566584148018009595278307678901053516062830136756915410323431559278998897,69726994941171829658781651150723662239878085454047855274717623761667111923694853562264192655600760178,4679299420635955199345627602391197197214930405733553905698096919232082599972780370739256952672044501365273974,15253321441563929558611061839476137352506057717400027865971669411743591560416969213425966825715064,8511596062154764362628864894396695929821081166267847217769929834936983671464986471708170962187641,5476927231745397069238715463044,314022468434737110982978546574387098969534058716118297593454094607995024182188988294316400858183349255857080262309254,4679299420635788317193889191300654883820300087796726103727465621785762910039619645089646164844431225936524704,2562195931846859274067229085470798841993075492106238849973971983291023663249839738758975703327621052827876106161836925971301746718113,69726994941171829658655661214897854385082424995254369135610246973651573477331660560760619699900888484,751348862987041397653464590033461295030968032300447142,4679299420635788317193889191300654883820300087799538392430478185038204874347911420797393059606143529711154612,8825953877872353260382071114899724666043224807785593503675899817739754989853517244987938569687136777810326972,2572472061417274668739408456663577654962031157504633087921320673072749296919498587322899325864188768198022576544122254847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6656363664888918488420843622905917831755732185467757430725701671604650241362148215621739413503961185475365117031362762791369983102210711494997789328056044284117329548853571885358651998683492594075609637728326228719771752462888720494838061761368396618516157506835003244249840081477538777082254335219340023283782631200223360910922102870181735800186834440510312148535592901753059127385438017294028150635954742827085171229659262359256157022819011237860120378406431791219268801675409448885472474380102678639067281655727252912583192695117811805368446786420934952893451325693582032423567337971817850678886216971315169435676123686158909291533486069305262891938901585210844945853422602234185171660276716217764234612035037013019975036859746437814744658231841848726123176949724431541715255786446139080878100064007837613896941859437964521299249403999491682292433449826977918684296791666843828425528346170515237405267501870699809219146437300816542876653196789012558703463280900465966778225480808126142634101754991199633422696182463849148916042194103117040270031865483503890075980973294965455779476509668417230737889064682259686498693108745189359309427134883973763996062639523123965340318578608805473916402223280024236461805236716958685865758551949078572459025010659458234206053725450546772989309671163278238317972529993914756387075919077618118738839193849282032417987032438555476828979151186397704136876817359490530298302093812795332233073492557776278843695698805991193913539232421234927711616477951377716419013371256644334466621072417675392041835401276277393586131110001592013645954662412750272468674255370050834079000916133871567438332504911445217121107736626214962850186605776357079741676851080275303776814458260248822730141495766362156778211746938074399044203171914451462325803177636005025198493603527360486615495965620494448928628710462694128080910517733648956351222107125562850069282982953175550844092843987079187484730122427075870946620410561277748118017574694095084144724526105608871299741379598470858901912849520597846429044553138074819733974533086186159819793139893546943250036698094904389746789970217757104669644104206422217031438476394231064074984578932457273046011670706084493582348516469046083489772864330995039306271977962030243406314879139994762871220741199609770491665536560427311439746286840286253670727071674575879488021760722172972777365861615147757683210544063933233057912195475092019358744101386379532498529013607191478351574859533519623290241654682814599598597529427977953365254641755201812875832976681629681046058251832098986793616837128719960193784632688826109973003270993410315336194381760656865248032800987145473671288012378159101297094488260560892562831146826637404039502294249312794413098787101934494256871390143809639214848878201754177475645302793174785587321649588953109286831272477334419240902471660748283382702813762651808134764238267559140416651444225554333784026796302086776801862736142075345674211018202853967055498892263493251323459275139930669679220191215653535770020631284040318689861670912976191601309192166236280603649952641434898275993889072576201820)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664939087098280025495505283712295011895392356026437430528326883668285884389570754365]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 318 s19 13824 (Replay.Compact.unpack 318 13824 44592339053493409247381482638861596860933874842748964612341546441027663460800091244074289584916831054479006254458895903729731187309968054997278099073376030270107841324057794552798408565300937774396813584590306165114520417202303008343614328352239569039292584781416907291078356873097162741900336268952036791182013671541473316764983067202173278632412589004378205593635102707996774350088755296611903045270730934170812912237037684261777688936891644103200752395401194784302165572768714912151109571565741953673974924141641735150818091824615396670083549289096521232515916943769363165519237576872437815669564127284303443558554032007012801613464207735876643312339040023436365780152446819271064698810897730233449045064149301278779819169712356849091112675006340840602862286331393694052870859851142194319129816455559621966241333197745283254041399195432265818971562790483725883375518641040867560042872934222789059593403403093945147571396435521072872917472480897943432727347872278236986584228411164903985006065250248842922226697372367103716955926315604406493975239861337245043101055228465965556648328210339998136939119299485305851837856635409616897057494739355589330470469367384931255224397155270540685845030521860973272107413718539574266230005275179651405112831430207363264217891061933352518206281887030621898698220342074109478713156503236802774159919649137079017115252455630547754641553318128919007211225370191677503265760199172265011763274606823853262712580808647868367756770524905251536190322862909922479077988463339380685526456602610925679139343374186615574238021489322636463944031398287135432605787260589726742027249022744893607854491013185723900608832392103118549978375253977931302955572701894681505467057809504751833885874115111199108380522794452163426964307218421244060703980945906487914319971959536880631963872634088904401)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273314505726763879643854094726954627418861445954052819255304 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14141
  rw [show get s20 14141 = 62419173374090228273314505726763879643854094726954627418861445954052819255304 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273314505726763879643854094726954627418861445954052819255304)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273314505726763879643854094726954627418861445954052819255304 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273314505726763879643854094726954627418861445954052819255304 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=78 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b38,b39,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b38 b39 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
