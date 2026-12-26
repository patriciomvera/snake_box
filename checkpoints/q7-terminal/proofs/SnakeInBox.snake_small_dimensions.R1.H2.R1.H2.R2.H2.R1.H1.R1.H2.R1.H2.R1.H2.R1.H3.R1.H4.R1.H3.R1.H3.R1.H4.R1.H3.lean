import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040142859982382211090) (leaf 31339638366229)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4276505))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4325661) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 22542605918217) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4358443))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (.fork (leaf 4374837) (leaf 34638307680295)) (.fork (leaf 100609542250547) (leaf 34638307581975))) (.fork (.fork (leaf 100609542250535) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4358463) (leaf 70922862583865))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4342085))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 57729259987013) (leaf 40136939708425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 59929625501773)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4243789)))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 4391247) (leaf 44535523156041))) (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 4211031)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 851768033450251791294591041608)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 68725718605909) (leaf 68725718605901))) (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 866625127531766708720460546078) (leaf 4211039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 124802288099427) (leaf 124801348558915))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731273482279) (leaf 57731273269289)) (.fork (leaf 57731139051561) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 58830516477995)) (.fork (leaf 59930564993069) (leaf 68726792233005))) (.fork (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 68727329169461))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4268551)) (.fork (leaf 4235779) (leaf 950815326183454877938036244544)))) (.fork (.fork (.fork (leaf 4358529) (leaf 74225961426947)) (.fork (leaf 80823165411331) (leaf 89619258433539))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 110510650499207) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 980510172086854270676569718796) (leaf 4505997)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 4571535)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417976337) (leaf 88520417943569)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 134704470073493) (.fork (leaf 1005271995260933923337441165334) (leaf 4473239)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4571547)) (.fork (leaf 88521223397517) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))))) (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 100617462112307) (leaf 133602945163315)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4571573) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 4571575) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 138001260109979)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115691405495)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 105015911309487)) (.fork (leaf 140200551866551) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551768223)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4506063) (leaf 132505178595529)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 134705007206597)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 136905641107669) (leaf 4440533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 141303956119769) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235))) (.fork (.fork (leaf 123709890978005) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025179297) (leaf 123710025113761))) (.fork (.fork (leaf 123709622460577) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 133606032564323) (leaf 133606166782051)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 135805726941411))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4588007)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 132507057873069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074417)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191877809) (leaf 132506789224625)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 104, 88] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578824383)) (.fork (leaf 140204310388959) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 4 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1335331) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1597507))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 16 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 1204363)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 8 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 16 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 11677319203)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531467)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 28925100048) (leaf 30133059600)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 38 0 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (leaf 2236563))) (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 3285139) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 22482714648) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (leaf 28925165592)) (.fork (leaf 29327818776) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33354350616)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531491)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678243)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4186275)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 33354580020) (leaf 34294104116)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28925493312) (leaf 30133452864)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 26912292936)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34294267976) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20201455694) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22885810254)) (.fork (leaf 26912342094) (leaf 29462478926))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 21 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 41 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22483206228) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 33891713108)))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 22349004886) (leaf 22885875798)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 33891729494)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 37 0 (by decide)),(endpointC h 42 0 41 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20201734256))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 23020306544) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 48933166587913)))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831885) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 683387635040142857783157604356) (.fork (leaf 683387635040142859982382211090) (leaf 31339638366229)))))) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47830836387863))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 13745439023113))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 4276505))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4325661) (leaf 34636696870935))) (.fork (.fork (leaf 34636696870927) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 22542605918217) (leaf 31338833174537))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))))) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4358443))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (leaf 4358445))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 96211495673871) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (.fork (leaf 4374837) (leaf 34638307680295)) (.fork (leaf 100609542250547) (leaf 34638307581975))) (.fork (.fork (leaf 100609542250535) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4358463) (leaf 70922862583865))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 4342085))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 57729259987013) (leaf 40136939708425)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 59929625501773)))))) (.fork (.fork (.fork (.fork (leaf 51132727140365) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4243789)))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 43435743043599))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 4391247) (leaf 44535523156041))) (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (leaf 50033618231379)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)) (.fork (leaf 4211027) (leaf 4325715))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 851768033450251791294591041608)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 68725718605909) (leaf 68725718605901))) (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 52232909938767) (.fork (leaf 866625127531766708720460546078) (leaf 4211039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 124802288099427) (leaf 124801348558915))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731273482279) (leaf 57731273269289)) (.fork (leaf 57731139051561) (.fork (leaf 891386950410734484999266664520) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 58830516477995)) (.fork (leaf 59930564993069) (leaf 68726792233005))) (.fork (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 67627683438643) (leaf 68727329169461))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4268551)) (.fork (leaf 4235779) (leaf 950815326183454877938036244544)))) (.fork (.fork (.fork (leaf 4358529) (leaf 74225961426947)) (.fork (leaf 80823165411331) (leaf 89619258433539))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 110510650499207) (leaf 110510650499205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 980510172086854270676569718796) (leaf 4505997)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 4407695)) (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 4571535)))))) (.fork (.fork (.fork (.fork (leaf 88520417976337) (leaf 88520417943569)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 134704470073493) (.fork (leaf 1005271995260933923337441165334) (leaf 4473239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4571547)) (.fork (leaf 88521223397517) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487))))) (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4571567) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 100617462112307) (leaf 133602945163315)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4571573) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 4571575) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136901614297257)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 138001260109979)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115691405495)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 105015911309487)) (.fork (leaf 140200551866551) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551768223)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4587977))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 131406606491847) (leaf 1143928535577249675704961974350))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4506063) (leaf 132505178595529)) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 134705007206597)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 136905641107669) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 141303956119769) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235))) (.fork (.fork (leaf 123709890978005) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 123710025179297) (leaf 123710025113761))) (.fork (.fork (leaf 123709622460577) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 133606032564323) (leaf 133606166782051)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 135805726941411))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4588007)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 132507057873069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 140203907735787)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074417)))))) (.fork (.fork (.fork (.fork (leaf 132507191877809) (leaf 132506789224625)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 4465183) (leaf 140204578824383)) (.fork (leaf 140204310388959) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 4522495)))))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1335331) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1597507))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000722780211) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 1204363)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 1335443))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 11677319203)))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531467)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 22482649104) (.fork (leaf 28925100048) (leaf 30133059600))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (leaf 2236563))) (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 3285139) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 4071571) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (leaf 20335231000))) (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (.fork (leaf 22482714648) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (leaf 28925165592)) (.fork (leaf 29327818776) (leaf 29462036504))) (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33354350616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891221528) (leaf 34293874712)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2531491)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3580067) (.fork (leaf 3596451) (leaf 3678243)))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 3940515) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 4186275)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 18322194484) (leaf 19932807220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 33354580020) (leaf 34294104116)) (.fork (leaf 17516986432) (leaf 18322292800)))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 22348824640) (leaf 25570050112)) (.fork (leaf 26912227392) (.fork (leaf 28925493312) (leaf 30133452864)))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3285059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3793091)) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 26912292936)))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 34294267976) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20201455694) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22080503886) (leaf 22885810254)) (.fork (leaf 26912342094) (leaf 29462478926))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859327572) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22483206228) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 33891713108)))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 22349004886) (leaf 22885875798)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 33891729494)))))) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (leaf 20201734256))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 23020306544) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29462757488)) (.fork (leaf 30133846128) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,26611551472501694385986224773140498,2535586541190792238241093783572,186104251986539797038821883895200616469,43974660955555465882030788471492630,4476666847251496850742612987927,204715715923834479875035254791665913882,26611551468874179003327384360587291,180786690887054981592196098807461842972,22717804197570936019325552790081566,2795589178279578608743152335584827031729545696354209435682,42512821916204311943080085215842339,180786690887057399296261342489443831845,180786690887057399296261375476134842409,32886730854116157514563312765433374896712696565805,329669314529127012267222960764056244270,180786690887054981592196065821307703343,22068687851214777970012097658523709,93547479454289463579724541379562873431461571629123,180781498580256658232740009300354928709,43567269502090665129625028923592775,1481004571746774251303190768474697601945673,20771653696034759424101890259423307,6106195643011926410764484764452906240439518029579337076818,11374735885754240179592093751933363458422509663,196739373710084838569004015051107209312,3169205089899514502266808701025,139864739938,145237708899,143085244516,110339657830,147387617383,2951377208353343733151826251880,129667010666,139865002091,149533528172,3347527697054309484932488564845,129667797103,146311647344,146312695921,139864215666,42918648374063510722972253082226804,159516447083345077272912675471578501237,101030090274871637800221066389944143990,3288099320137791868688260272247,3288099321908733349556975439992,3268289863133344097525284802681,232140323415797669238149243,28337441763843861024893,2341300881777161219535163002824500014649470,22433889070751412424831,35537218114064400260445069748408450,162180745131974368052331511499049046151,35569628338633139753097,220668398984603230484223859161219600664,20690524005632652321436197424140575,19229546761166655046053559698624839,6106135774058810131717115402175271376124701255907138638179,7761601342347372803214149535614483935052206444,180786690887016294932716542378822078829,24016036828635119678110564402598255,25962128087993308903481781278216594,6253327169653024944669174971944397190839779549513811759508,763345601719651126025963756358591213597095315216044445,15543241089979606477895739149176613978952910138091966993586131086471226128780618895783,334986226650931676194581820187061522856,329669314667782341296265542130132849065,165508114913033589042080036710906237361,1889952173000348744244794154833206655295847277939232874101473916609084489378042347,4418462215346754092908627051386433168362302068418274136738288441920745420591872925574042100098883136966937457364258001407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 366665356047306141914312542005029637328357189596194004615425219077387733532420696716517735282584752384581512844973898600804027246486319045884494540829858020871430945915377292889925617417759671676714390914969474741541331723567254494509367920624265635267319472193984657856807168545451256739698121998524738978941750898150173172945051695716083255739831654311757980976029387152790257505314412289767322884390492677050510929632387435830506723415480919806501035486546924760686323908929773911991187405292757940967274196393727373935972141117906761696433737891325631207825246422785087391788412513451331510991538286692684638333442040859901833676843087075825756765967576307617202142886936757167017113510925064192339754463156231786588203808882033339845111448414841154872350043713495673943280799405587978340074967470384319632566426865201022521606185440784911226450485187453690531682208724214266316550756132070794470216645349072300425967701164564812525876292256692468475662014643702539138183145312056751849746500670279250088677959856788720935476017159273174293884161267819386342542929716604585433664264567823475985303406391718964586240018854696299773602065721882640362373015894482713437478601042716839092483381514946399896496481300692935281089027009877550303760107086389266668696923841689740935680749430860735246088367125254370952202278152645570701349133665881644208455497784700070343516764388872059056616295164362928819391336312942827588479377331461381994217930459710143117494570879622813403810814402901277869825686586377684447117636106639506058890980652259667269697748674238706569867350192695917462119179201405518361472918341392076174763047061219757390325737325141771522391996279486283002268854851607099323730805306313380240955413618803551280348704403248771306496226052671681325463767089672970102948122753089578137122999715086655165652264882357384077973097827947499790669498247390018243801860223312377591853369116478490056787042681379558722469483808168751946484415426397043992161354619939829877251040217320589829100427263127077387281898680239542807505747626526147611831587037792331153206799422855358846800653080473995230667756355174305604084927491169924067808334995689134096412323693773528874466963084746214195630923765573932698266832140444319204026497890339029699331344868448654808167372126218222193184081777747231491078866450129039090585712494775114092320086135764470517497569935224899579006080358762658820132142471941985278835480139975650414910363774505856863272906269169230479873273504644395411392845846403651779064874297101408500625007890420516105932467294390359341727392181342163918471846018210868636717674722914243333022943264787568939570058891476799231516387491812846769321660144137514004422499374375920245622996164901511530734243072166510630384611864898791691859995149192853646901058105288801937000089196207264323811608978207492190144574178648607832189072920850580777922273111726546718714807216933452227126422118459882597330713012221935777598273455667987319822241903481138264954011843461231712922091041410545419650905141661258840992709423643668508437715428597190127810305942130206541876580182001446)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109646286007343011323707789946,43162096766047774152942870219264635,24990355211791360284353322327610083,43242750948432238402841872903017219,180786690857339584946068513693184037636,33207904783999414309699,1654200045326947114970309047009616568381473559404812007143026819354604420678407608560007615300,204715715329584574506237204186199102281,297767842154862020708585894520412967757,314022167692855073746685016477934839979118367691130143902764347852172873065224858410193295402421026134244628063425359,2911758290802637286683556647761,22717804197572706780649241734026066,4679294939232693221370652563541134937046763377160499156714529051023738516543029601534360896251802787174781780,40242836246231324739646833957540693,148459852630,334986145461866096401557601740264313688,571202994944366612275426202778521467881527453935038165492509965289714509417658217138093527635314260153178,334986145461866095073265998020944335707,2341300881777161219535163002771723456516956,4536095224758220198756466627426,22068687848796335998934887491474276,41657524977320113908159717963498964063937754141544,827662427258572401453511522205702636180330,42594189297145527381072347183256428,35374632025900666463176820036080494,24015016763624158979734246875468662,329669314529129430118844100839923422072,334986145461851585601670849906387719033,256314706386364248303080314,258732558061622304208327547,1355834505569657065274824571646329749771136,329669314529127012267078770800868201345,44542568424457712653901311507501955,19310735824332138836455026089268101,914780032049367663205597321200357838721929,957920064979232636976704988630423006101575012922626956,8511587902073461912705499535248191481619891446780997049163618672563704098622969741203021647418259,41945152189828673927506035142103956,220668399459952862018772237913366631322,220668399459952862018772237907192353692,334986226591504507170974256626002563997,24016036850396227171037260188619679,32453915510860388584745727925982112,32453915510860388548708134814192545,2693952182760441666778899551140,40242826342711010456606833787802534,2236792334558610117550570570565689294668314910799412154292941338592435032315813879721081541544,26611551472501694331934218119287725,3941850149484205748954369037230,291121621541477460303176515840265360304,24502874109260193320881697697502130,1644360053834124834132871930343378427253683,220668398984582678007402633110841856950,220668398984575424452448907742681633719,329669314667782341886543331485206188986,26936099741556029352577140663915454,1312278361954264374989103517026549001622465,1481004570367263352856031381048371540399042,180786690887057403723516010550748517315,2220496046747934250571771155697680744318563725654397278212474527874614895085660759998836347845,42837340469862738669863241236419531,42999599746691952033254819246707660,5268800961895575607762986800077,43486615319706200879726026239841231,2273458982132630867103402592957058101567241341885399006804391866680813895711553940432382694353,2240866406511279089723107461942508050990417847586744026794213619491143794915340553133448336338,44623321634791469722681343337698259,2232718262605941167089381829828137013284872536016392895716291370570741182884240780235936732116,2273458982132630888814750743596324576505901903889711620729014179557828808879507514359604679637,45110475893359959425771834543510486,45434994447018386152554990564086743,138791064536,138792375257,138791195610,138790015963,138790278108,138791982045,138792113118,138792244191,138792637408,138793161697,41944676733798531495709248820712418,41944914447302065171209562179834851,5120248157181329974775091893220,139863430117,139865789414,42269195287456958222492404841288679,145238496232,145240331241,145236661226,145237971947,2204199758937258340170275439551139244091491416500757174282763091402764931519600492422147183596,2204199758937258361881623590190405719030151978505069788207385404279779844687554066349369168877,146310075374,146311386095,44218049870799285927118155486925808,140937171953,140937827314,140938351603,140939400180,140939924469,140940448758,42593713841115384949275560861864951,142011307000,142012093433,42918232394773811676058716882441210,143085310971,143086883836,143085048829,143084655614,143084983295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 928858306003585551210669227531433867050768444905836879915852722376171185845301236202133332965050608708715864609553592569712389053152898524409562767607222512400038855536809837702179865250429044852397338790014434153950994578084388516495414828000186660550907925372939832947405835947181980988887204065365768369865662633929945099914324538310479748754626397870172081665999327578097330323709349644634946527454718628075309304656859515774079408321812820285691639358713418071183814830767536852515980303995624334753140013002445646084136928269223397693535072176722079558570365822786891766681547747746136394366034148290162492438769480660874487270791498350828997346795600509041345993734401477844967257333333546801218323325667628383457701878030977338606830835254849598147097875810208364191916399779398718629415669695995431204669984522046189466148691512025074310728787870505971467629176963532526434836881759325411213768862620100465880180725580577151032890191620288897014654763939886569084428773876524808782714455561626619719815685610933498913981041724127849245372802907172630669075856985912942970002799029275524285622583262534304130922580036649699117199711363662948858577309170186752280779761679301690459605891885771953044974245550623014869145099975734237871897659883091517357442997692318621979793113024558354567587142687721147585309131050747904713779688135875193292492092462665046211992725231905515273703857499956915786179658461116635777123963054175390155756633428331839994297637517122405180239236635638131937718808614946362137095889628275894516508564406975181398685327061212504319424866606108558872841114199831651033830476074277310413741090169896370355857283683422245900013089482602546865751074446340544931126867878840693771536446431880817157192884229809453132773047114128256745245212803143523228392432091291347638464371809508676041273828466772563151881155798562170369441966032862266937709573363269926395119878570062840679790131004055591207605062859627039043808240877807065268434827905368186541524706386265750311094569258298843916976200714004090004940207595874771820817169580570839825203745574392965605068659057034920831550007021608382674832899458979247065955830482919476589443236382395303315654242414105323812600362338280361518458797314721053279621464833832591286629202999558147981411706166774612431685491513817398058141103922782407257002526721553306714636787042721092841532553766326844210331900751820073356982705059685796750696276812529405506647130178460144558698327508819577874313095607446408987722630124092093881587968122466923907305117214712349994978881721664322674781418524162571104681440072051850998913229222993621689344419990103293386224280017578912133814611707630599019060396928116897016005475910373615468626890817946010039821589847561708260845123279474456294025189528489459358380335482182549397525054119867577427978659795474229245733410804686915471182431407546767363981752574544732803083727105317770220728998002384761357270587735017691438126385736137590563576657906850052284878675898231012831218943349246616126172062444543884563935329916839328298922780685259037165935552422049300654412447902731443031091532430150199338659369732238712539330280702996973316919398811155580691664630546674236149127325079607397700028880768291284147742428780295352406744597898995799349640262127684513978624443064945477016)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [143085179904,143086752769,143087014914,143087408131,43242988661935772078342186262139908,144159052805,144159970310,144159904775,144158790664,144159577097,147385390090,147386438667,147386045452,147385914381,147384407054,148457952271,148461098000,148459787281,148458935314,148459656211,148459983892,2253088622369286006240718136072964319956726657948739644298030462187270082713920573370548720661,44866710550035289767768710353130518,149531694103,149534315544,149531628570,150607008795,150606615580,150605435933,150606418974,150605370400,150606681121,2285681197990637783621013267087514370533550152247394624308208709376940183510133960669483078690,2285681197990637805332361417726780845472210714251707238232831022253955096678087534596705063971,42269848960903835281478738002482212,42594367514562262008261894023058469,43243404621879115461828206064210982,127616597381139409817474135336864093223,42837994143311386508185462827783209,42270086674409139736314939791774762,43162037289307330768059620097659947,42513000181990477314493308056507436,8762595218031459531729805416698925,8762664557181212124314915003831342,42269611266746657269405941041075247,136919246339342239578329906315002254384,44217594224227918884573400583509041,45515668438861625791706024665814067,44217990394058842542234905365320756,45435034065935641765066899723588661,201928716470574598995399053590041085007504096607032715715701516034497609946094678778680374,26936753373896771997326899487872055,36672854840490146402280107889759288,2931508511770125558515583161401,2931520601028285667213412930618,37159692081219339868212979138925627,32291636424574613711617968346076221,3169281252668908119266956416062,3169281252668872081673844429887,3763492480381300689683561190464,3466384448821147227396076672065,3624840776211147409582806471746,2674044787859293618926168249412,4516285764802221305012859180101,4516285765982939033117443494982,4516285765982939033116906624071,3941850147122770305940413682760,3307908780684068547398021354569,3307889435804919377075756274762,3307908778618033211142551573579,3307908780684086572792720856140,2753282622960706511864854680653,2733473164185317259833700914254,2931567749578026538715247285327,2931509719957967308410813944912,3248480404358026903089242707025,3248480404358026903088705836114,3347527697054273456135469601875,5051104882929962842485103203412,4516285765982939033117445461077,4575714142308998702820923479126,3565412400770423373424914338904,3288099321908733349558586053721,3288099321908679299764377228378,4753999269073820613670764811355,4575714142308998702819847902301,280485769175762097949789580204547707998,3406956073380423191238185063519,3406956073380423191238183490656,2733473164185317266431576446050,4437086614293820249297305212003,3803107770711898492090389107812,3307908780684086572791647114341,3307908780684086572792722691174,3149471793893482829642153792615,2931567749577900431328611144808,2931567749578026538715785073769,2931567749578026538715784156266,2931567748397308810611199841387,3248480404358026903089244673132,3248461060364195340917863093357,3248480403177309174984658392174,3248480404357900795702069695599,4496476307207549781085215986800,4476666848432160529054062220401,24014927634359034497631122274653298,36348613544294680262278551577203827,2931530272877618485211369182325,26936277996459205673996728802874486,26936278003712760627722096963097719,40891863459700451058748290502497400,40891863459698679883016460899718265,116933601584033242607104381085009596091044570010746,4549711394572603867728902718383357571207631996,26611551472501989533895802172478589,26611551472501989515868194491077758,354244615838900883189965544579389297792,55541879522581700097206277769239507006087057675394,4679299420635888453825822705150584480948665789356149851040524218105943327451208234848990620148202081303499910,24015403025096113002293316307948680,285803330275256584802972368094839116937,7239232804119049745371730425634590856876680098575943128531986326590612,2232718262727535835834606875958377484567194292167135831696862372037593937576258073232117175449,2814898823222011153470953464510555282019482,372203474579307724337596985681841820828,3479275619725248328983523385117586881175983262,329669314667782341886561352488838501535,12163171762660447947238513916862617852124649401321390511265,329669314529127008725412001644814013602,93546855044296986888230158123121833838913463784615,38944762012252295673273344550507689,2874788520043643710325391624171279861748906,2700651025758472939899007879572004011414699,18323802804704134134859082079488310952096219129211198517603326584852238216587071638684366996083884,163510459935312425160913995496948503725,36348613619248818930129712503493808,18724300373939304775308148649395101973584226227153070911968396886318904415170941741813672387384498,101033011130056508903720690379796518068,1807694918770379624425913676403160939730101,1677031144686099795064038543006562897466551,25962752094399687139712835882325176,41378641290187205579067107781088446,1355834505569181663658741819946406215292096,41378651200962255605644567039120577,41378641290188386404914592797889730,763345604172994457320788333316564016785796975349732550,1355834505569657065274824571666120959071433,1388501613280369568504978614305522044048589,41378651200962698327502338215843026,26936109645077081523396694264648915,26611551471292768566375994720818388,26611383109028836191610010159289558,334986226650931676194744017943636219096,119642852593410636267825210153010730205,348927703855761219698350316338267919583,26286993318060046824709804441834720,204715715834672574343773432228915320033,2918337352985941592883281858904180409832678,334986226650931677965469251263178478823,11106778466311030889424649365797802807315404008,3288099320875715681430851163371,334986145461851586930250754379193521389,1388517564747208818371342701224100002272494,372204042546194121397460360335843202288,24014927625896553688260121381278964,751327671079381300143742187551609514912241527158019317,4753999269073712500858944394487,24014927634359181999515117696554233,36348613619248819020208301852235002,341258444614200906683808091031364788934652587824747775,334986226650931676047007904981048890625,24015403004543931401038843735184642,285803329839493228493781202322612229379,24015403015424263777570506307540228,41378641290188386170687825192129799,41378651200962255605637966211028232,45191318289781158529746954191279370,38332784142194222869464310733201386665479673329821413556530849005002340607338027796347178447138982222136770401548,2901980534962489597410538748409165874566413,36348613544294532688325962169226511,2700651025271695116664775025046064295482644,36348613611995264138558121526695189,36348613619257083251618719209002263,766340951511002621066085786038799178447356184230630768,1481041795972633923619298724939391830627697,766338759526155567094075958209978723258569445291595127,3437802975895854478519313981234511564945097716760127013005108197823874,170161873984468819755288980113263957382,334986226591506925170187438473491518855,421299188653456244127075010637134049120287141735161191023669450134,51428123614920933093721679138326802435393016487147196809352602,44175248058517481658447469789109031952479024062912815759959953306437457361,15543241087266391953999352356878229931135299108023940961671182770363961756035255277018,1419779519067570673182785866381491300033783148637501229573916646302929787040897911735849027581897272021190061564539504992043025929727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30675741411215712597868909420340351897476010305790009516823920998789499959005137555317489398855889829398665376037947554483734347964768728072988337762397039027778113058869693586049825396874744775578167177072547650777535920729854205224551877104693040192027202754528921663693846575472664017481718926800141602802875373114905426125323468853862401028061427381026381584075853834563531443293087922109983558716400190145942300303829521586897612325658258958807498825232647730062956819663519445534781769671355800184557250809290689320028203074927323611566794452767563136982651752452303867662454761827002510567027904415337183508112462665649469565392242232335672628212904384342289768592012231664057333927135834961585489410042149625471439339169277139553105989522142928032446741779708309601503642186411011617905665101532497376923055387900835098520451714464408187613753230519996748462072055818043656598214802535597080774197532816918581425125021494347564530771276633031172123452254896585373114990718122228410661605603099783457368814460163605459963952696383968757750104867468864329997400040967291163208414216568274901290617281437072911279212005405553668958667470053510356602122616801564351313843727056114613118548391188844784664482560593407035722478152304440352070102027412165158081084139946103420452547990423202911764985661058394609741839405098947412899255457583086286885863790576359310385575140239661525946096741335867554965662945236820124342545164709416431830838590364270744056872701741849382756658476238590270805484911745078248303728006252750534895441838901844257639248365401429152841461449289462759957834900186273053350325746864249237454931954253552235124861753186587182978651155898785625156415438156652657028932669261534504168760814431440944884852779875075275506857278682275570392394449495831081853736659939085889540554978621396842306838979839078969425496153479648802338272352942342606560011531193512400123575052019764756163721620010469951177526653234447770452454539145569417603008117841483396658519774954371688166335538028104136276005669581583603319918575542929078061222271412035342318958088812087105617325548853883520193914727653968820851266049718049965443661751639647456637663717249622985385256872400633107816247979801257223668952691577970316187200736325744105614905556610131185281013318562811532177420454252779160617935357523496627154302408459504271245311597394214029594550851195234743241036029450743309796699455406260716101952329683947315879037417486123917314972719532472921695729299807005949318897135097012427524996036058477104408189678661319154996197395268722654040853435952841117873375356743718871589744777885532936509639929616090732196632767879227531995508577623921023714487987976459830514094242992624453917795340524638896481188901909533304846308501825823208025763944636087484408290158148803302884129493168507009120194292680794080475410537829633491731458708045225962693201330083839821316019106927063986328008668784011837100698793051501110097509386298160470563439431605529313835564527413837473002077775829609474751816130396010110724574088004530518257284591551425382661624882172788675535985338428360229994799790606215274598546734397379642145077131376286659422465682351562166475690868683095312782852779059918084411143242545585582570130608462908197020467127707659143450915466675404980226241921263822702767377913521113892889341211013084107860717207170634628251357150407966663681453743853172399429096882541550610389381814694331310628086120017307878490580220323375588771650376339469153608749323276440920534296014149356805251173273310202354957371442862430131553210651744941557503973651414718663895508339421198160201863674251707554)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [107672989922924603427946649144337168615704443799778809363174995,36348613619257083251634114519373529,8544987156874821368142666895469717396584099992572840798835933122557346125814578132054219333670687,2700651024622628291530767023158802714629981,334986226591506925170187436274468263795,1039013191181001509108974872885865935084393091545423586555771475082711419750790225475676510117,2931567750906282192812317611942,3248480404210543035688134416295,180786690857339584945564070951157766056,291384330431801867641821097,22068687851214777970012093631698858,763345603592891936654954592788647994173244078851626934,113561278395,334986226591506926498353009581555980267,172635677713468772575885012214869992071827330137684064172608075984645166492529471664279497879633630086434709783124816071198087167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 31934765507642395943037104852341100677568731600109123586485852406111765567568180658454231701395667306886406062307397423828090531542775122680718733139549662002784427036102824719132773837835142287719080862459192066311380528190353949415231476749080194864334534000132556297524074617493986928413423002676043443209405550699890992737162454473261753282489969568669416537241080768400902381268788469615470980129735319460012829085082718786050045244280227133069305745972216744554367045025728268887987114759558015017950908427549732083189777174385584888675436823950862299779508141219535117807706199896951589074374248946789764387794096193186203748026682629784011936458819138007829611890735165793308968992754894252509034873590884178906738689873236108748481831194037465054750684299726912898432622578555608084561665657839144902014132736086353639633256327509967814974087094391837831572860554425216050335094517061304673343922472544654730204331589674430375996653017811407120015942404171017778610801129477107330133702928995946671091327962920007978653163214083380759278371469246989302520789810063349197285866040894650337832011839138001001580722049994503145516502313753875841387438885139541915370832711744921280396657147749094767110693616722733398474383131091849681471437805011238481342914766486803839451718968540377140057508715924120190274709921917120829188874489777684994615637282370770940503944974445427355218470274736736167861841616262929990739274721576086668273170803939964990445939719726101695907314691574510560745472573041649338948515394992160218557774257207837460375639168443070014571296031622974792931544784665724401017794881007973148620261864610483276120705846773818187420895472016039276625552873105051868257868663890475489070416545657786485310761842051079504423606486782388215670631253474480054516088268946328306599494263191325516394938619730413368787011222755157810028277635953039936277603825795738670384749771765042894885874317083847832180951103114332616602644293656024658291830874202045560344660187459835454735303918643389304584884318098022538265851577377028919957793201926486648083419438294018166237828732742521968402011798607030872798245171286607609719731229377631860633865437812127893438471980520688140554236156049568123722074984702611938359781728809598688669553842099093243970894724754661687470651862073875693228250353874547987867028949089130791598722256979277071034435912040641299781163610383320155662200387767958684642982620259927813056559011010888965922310286867515820354720770911594409131564392209343886132249805651100277724526372313887238597913296378026497156744386495484244389172950359660974849230273471405760478881182681817507404193719242682738513019253546471785472939742827506728431944463957819235425142734667753964497320286169555984457852400303759538245917047302297349638370552109662806745012)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [334986226650931673833344533357150345224,334986226591469448026535107444248156170,348928272010818129802198241841128773693,126832664939087098279904159287825431528856578379374112537255990032228092696232381988837509,329669314667782341886561350289278376070,329669314529127008725411999445253888136,334986226591503298392206174830169168010,3049094187148236516265884678856758157973643,38944762012252443247225932884711565,3248480404358008888690196355215,88324216976,1030085803425866628615685380246,38332784104114186549332307584421717633441682136917964369976371957053759452096902894506295334640117693065375881367,41378651200962698327495732555651225,354245183993966258135752028319805184155,2814898825899734948486219871193763530479772,34888101785837554388561591849425053,289791500574969112473386972039515609246,289791500535351403996074101564446775456,2232718262605941167089933969539173677983135903016660974261941329345598909658111093954603751586,79197345955,34238985495088146722386423364819108,329669314608361218967827416766899296422,269408099157023010857464874322448136472502234062624936,362234832558000212017263669949102102698,25962128096455789640779783964760238,285803329829580036330057194135986018480,36997502145959058812132676432304305,269415772397458143863466829732639541073837354066745523,4437085413632196007489959270582,200727545634048443732645679314963470524,181245383063859461870383145730450198027520330602689,993845963730354090201080174089524756296421469681981634,334986226591506925170187458264700819651,5138008103360318265636801966203603457954779550434155277936778487364407642302881077615216790856441373718059208,24015403000916416018380011912566985,26611551471292030570492455897831627,3169205089899388377286107470029,180786690857339584946068513695331817678,35374939035030409237454178627524816,2700651025758472939898859693068292361459922,2901971893925831704530549098773975979366611,5138008103360318265636801966203603457954779550434155277936778487409009132699942323898288227437766893748984023,24016086405474498940258565040117977,5138008103360318265636801966203603457954779550434155277936778487409009138681468304924364288501033773735975132,4437078158896686718790319642847,2700651024622568841397317967286723029670112,26936109645077081469344695127152867,329668746621658105445370254809787537642,24014927625896258540359344638302444,4437085412451604391172205091053,329669314667782341886993695853505943791,24015095995414188626730668753361136,24015016763624011405781651561879794,25963197680277837977869680838187252,329669314529129430709572300759698512118,329669314667782341887047811617607129335,5138008103360318265636801966203603457954779550434155277936778487409009132035328326005830290949834566589847802,26611551472501694331934220267067643,3288119872614595078127415236864,24989711416483701102559725712349442,36348613611995264102518327780743427,24015403004542750683297541253536005,354245183993957794326849152608494524681,180789044280397931634582743388680100107,24014897915335315691232747059419409,4437085413632196022885269641490,27098200556015585089220392424806676,3049095516376232303599166139747339716335898,348267877318712142683245419468543039772,3307908780684068547398826662174,4679299420635888453825822705150584480948665789356149851040524218105943327451208234848990620148202081303501087,24015403004542750683273349849848102,26611551472500956462171267321207079,2945645024209743396757208639063229174192425,627198254804726350785742427515088312738620550590106845451266905184961507911113968011857668262492486342956,2931567749135250637747737106733,204715715834672573900997489475398572334,37971087502988172222401559665482031,40891804028902583452531050313161013,2814859607994071457883925199271443317233974,22068687851210498055109441380161847,334986226591490000208712833665045633336,36997412994932974555168432090945849,2700651025271695116663889076865795320355130,334986226591490000208748862462601468219,311059554472671179879322269063951554876,2429059043897729396222146133248920621465358505450088929698626239424095756639048054347858421266976416475815313013887223372547551762756,22124778550444591446594294754788921208657582405,2901971893439053865579837921443282954590535,329669314529122176121204561909292472648,334986226591490001536878406972133349705,40891873363221060489669272447752524,24015403025095670316473141196265806,24014927624687332720740317417150800,38944762012252295673268945161787729,285803329681024809187524107456795089234,5051103673118321141768980502868,666178500078648016661749103677112460840699827462819618108453900848430473193163246064110751272959782305087866083055958,334986145461862468295644954169500768601,329669314529127012267511116365095770460,2896650335486922270927977336381814061734237,2700651025758472944737219338763801766402398,3050580465614582504431130122592,2700650360657697179471860376453654129318242,5051103672675887553964964518245,329669233399483760924209034749625669991,65041908008317137881781279712488734027491754711406,40242766921589419978316412020595056,34888101777375073651259213396515185,26611551471292030678585444024490354,354244615838900884223001227105633671541,41378651200962255371417799433361787,334986145461851586929980538401551292796,99640703079719506311526564543767047436064267209417361580267901,334986145461851586929980536201991166334,3383679019506195164679838232448158383390542095068301686511282872752513,334986226591506929155026502343768938884,37484418617267437644061476641085831,25962128094038380849515685307488648,25962128094038233131441306458691978,42269383506330724808859309045881229,180786690887054981149402183444394678681,42269383506330724898931301593291162,200727545010051708318298544116743772573,275037782020220156160457254703269268358765307686214265737678885534080244971112812546988448,359057019408000589192337837,359054658098656165780101555,359086538053597608091556279,27422946905149826026989546490665400,21905774902143333542426947486849465,32291636405231357677767748917238202,23853123972658047252902510973786555,203386325559850936588295129537867520444,36835133924361464179372770690439613,36672854840491327065958419338992062,24016086405474351366305971874011587,2931508511770089520916028692932,5138008103360318265636801966203603457954779550434155277936778487409009132699942323898288227401738096730020293,5138008103360318265636801966203603457954779550434155277936778486918278396145904594952354808322439194924390854,5138008103360318265636801966203603457954779550434155277936778487409009130706100330220914418082056303328467399,5199430377267353556949168986568,5546268806876909395149768038857,5159845313771883211573554452938,5229169955971864506967905409483,5397655544949697129464526445004,5556111869978225804651614345677,5159816296010221388152397011407,5278658539781617894542712936912,40891863459698680045194426265115089,5051103673118555368540612794834,24502874146737336648951355551455699,2931508511032147689380639906260,40242766921589124632237455900678613,24015403025097441167866622859057622,40242826342711010330503845198174679,197398795728060430382278419822793562584,15577564092362419610404890259659225,35374988619123491063346348387080666,42090562382727727232096681707139919527565554077156600036858089367758476679643865858878516299775074469463111866843,1742442458415038590910637794005344580049372,41657524977319446616675792362226858838780171885021,4679294939232693221370155118798997395688288389605291055957781269444994637155716518080845251385148151345289694,44495928696170856987403957227543404250062884986069645785956856943194290464653849639747299965833608895902127331807,14274088619335996136739946431877354068587583968,13471261792859105785240637401434445707944925665,3228176858256514768730339778221372878479748756190335273576602754247888175148537937629287838798533628041378902039205091810,48552154674371923909094,43829788191502278695399,330041766593454182076881384,27422946905149825990960749471701481,37159692092101738298115086899845610,26773830569670458164952863059581419,8762595218031459423623622881810924,43162017529416284924488251405867501,41945072953197184699051416328706542,44866710550036913135296989395786223,1604372926958157698836743419768482128931013011853154800,1676260545301552901382665167231589933876855180138912241,107872386159347065404812297706829627713147262336835170689194482,1666118846724368421419410788357719806024179,38944762012252738467190892680223220,26611363294734209913816903898601975,137186810360,360823603845458527924390845505505535530618966794637043824620756432837554606198083903099337611427836694270632939008266644538628607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1655599753564793885507766183106575572212540880527071342219202168529029074327036834009021300882276448692009273605067308139932107577543831218554726812063836353724963910340414176194342151064303662512304376100744703295302145069677755768999974007859261448916939971949026416495063527588041239521069953161774099135617061406010122908327444233804897705132277937732293827899782408698538210767829840971225438267150047103124972807360388499477136888068957376749942809153504241547205178094553661380542609471031620571689965239224470646477471317571790608080302058481739081562081901503328989460013158213993212685502691399380394321729315900250713796528687116270338124256299849450203399596365404513355099746866577446509686579303590576753645656730344020552739929144153953113135145988084614025529898561720552008913055463243970084637670636354653690715128170452834562298330180582989237507465420884866773647788813972143767101683185204237686393256375914442775192458148537400220208124773199874783926742988652894304323135195285462747905029074209190855458682902183438044376790454319884074747050208572199484554792882723762457222442379874479966489668891023625557466095630405492184175997806551798954125776594347617655800811948012021352767497254744607124878857369514181010020114528995813705076668222831400536566156616022057437890390384374161249852464433250878367602036658205114501925573740949776140445396259540076860790947955694111260370981816756315031974497770547906524999306934540142723118054429026287139579352618448394358175237831412580634837111281428746871987421914296012455862717478798189503374200296212505637520969557163906746704436023555913383609498353272438579391298241099265162456941093375491426861141846616178989408053559574740986344704529991411324465534339921325352726983080917180259364522989579098697825328018412133137918579171707769446142842863579617864394618967729561748788235134825618952679688332655343596087696112868717697913292899901938841964910217087937944183726007262991093086108748593715507479814088795817631446007602408990118371036849818444822817951161195297487846302794806250316841342751215205360554269722304818585002955480128559295048653603978335545112354860289235135326130190756929371074690315955164990493080312544965923528166996197161683224091527543837677765360731445734505941435029714542181964624713592376615928252993028043933528483719562620986770633076434129616762104637891069208318800658655467517957186268130753742958520323649488609351489642941659555090477507835820313968553098342508520520040876734230576633441897342424276123478266339803097489010314285902794188231633704731885068435450047447108474778922520411388957111826931922562908326443129215031259995882135197676889988453934238572275222058637959976781000913283256303823132771740402982493651275403030687873245918016856934304676270053053208218230630562455708267767169301282278519565334232081150456385206201802102640143557157813198201742587412317364235476162717355227719072042747045149374798210674754040431049406081532282918667285144196588331132259712077544635687186786877258443853907391027810225103630766206627199147099203503991441871750051068422528768493363343332506739243445389036974158818014070869418123837520356125024865331256773449857903747189247418792399987561732520860294960872317566937043175213441041915519142565124725918716391881571859757289987569621044584350925096774013457622464364373026511066020001349597526741012722582858093710622912621127578918190206792061413120141202848579725411715521003620803415949992038373881428927361725591264923452911368625744269041181271161818818666065806020673508771788926968090753994707606295381772287203158126740051064729917050627755398223464540077375587605415544318977673388925649276591792348801849804301388024741113797891188236826405112272)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [665273915421749022365218946284751865466688524043095887544566719901345968341992658075647562904095105849861,44645776712785657784040436596446718213350296690368852056187621945882092407218879232647456994373827738733381786137,137184647706,665273915421749022365219198257385628054578458022756311867690807097717336604199701402168879173044577344033,24989711405600417246976269611571748,1252389994361004062564640208081472282794535,43242770778445114142980012639427116,29207858387111308239065902180702767,656327998529549392757417177336650667416228707607184305220407662804042262158428654643092572959264841053434411369994801,37159692092101738279995128829876786,36672854840489556052283616873847348,44866235179851278362115325508885045,329668746621658110020739245842059762230,279013818114091528971235524624851177416826043947064575923644421697691693601206540370549306,2700651025758552178941706838402279394417211,166631347792662100779071171368931768274433159371326,36997413005813306931700094663301695,3288119873500074831258585700933,4516285765540217175348414257735,9809162813379557668365207738423880430771185112591521815112,24015403004543193477223899436587595,343610791872621557239770770623390915148,2700650360008570969491268022784478535916110,343610791872621556206735088097146542677,1481004570367263352856621676858730246052442,2700650360008570948939381839642366060173915,1595404420867097256681728889255074673556724579534215775,89397959265,329669314667782341887047864394165262948,265863855068840694855697824928510777957,334986226591489999765774803113902611046,329669314667782341738987399898625219175,22554891267849388579619525609233004,329668746621656897552262067939249232494,40891873363220765341770689896258160,26936277996459205673996728803039857,627198254804726350785742427515088312738620550590106845451266905201295060144035928209502302294659572013682,4922357907851473458932661787253,2204199759058853030626848636320646190312473734655812724187956405746632599379571359345549613690,81320617685381837570899202005939333686937636853395893769209027077689758916967185120220427363400334125703238883964,38944762012252443229207136328718973,329669314529127012709926804134576003710,13732668690003615919140289511138450768788008045973467830911,671146738650028855921831808245963268874635687745926355366214692900582808161085269662187643636104374743412286842575492,1643333277851200350167818181110087466559919368892455558,2357312293725581489278889859721,40288013329350044785290,13069553010992042246355860416995210182237063697913593567887,2941563158437869562961677032082,2297891170954439507351533886103,44715231907040337173144,353589089083546430226425327349546457753,5138008103360318265636801966203603457954779550434155277936778487275204661508758585049073917801876724713101981,14605058252898962407063339382905503,42269215117471162128203851665414816,338973910638286424698899163458362120865,850780496270947030184693009000118460968403774504092543313112046244,3248480404210434936088977513126,329669233399488597660252964229349907113,289791500822561956476607513468725762730,5890275649405061721445151219862687974536052866881351486522707626683361915760656396174645854719505874532014781,334986145461851586930250752179633396416,225985960004859883121437423467369732802,555406625929409567760572181243700776639174,47371563053654512605897,41378651200962698039232371055106762,41378651200962255371417797554313931,41378651200961074779814674208365261,616653585807895636866553899148732839737697616410024666,13732465152881297704364014811889153839608921599601142274781,203391599669690787708135267567518456547,904041075565377921905630841241999991822377204750490342,298432375498543073614266046162669148903,388068877769407265973050090,2700651025758472939902402098495965078395627,5138008103360318265636801966203603457954779550434155277936778487409052702800694625410751205844681371548752622,169495393767231306584718034141315504880,338973910638288843731310175021873175281,319035490701483669729178021451203648242,1399406599919780902522646784234539331885813,47375869029320257706742,344805887039305541485336016544890220769817019000066867501941468109660560951902900173680148653284118679974379750791927,2867130022761985232012685845854141345310282858695779554446945838844739196309734644527407669848833207199138755513749664263318471285497,19472896004294431820426746929126139,19473212983437327904354151263148796,334986226591490000060922706094232181503,3327632183375886398325554769808634382413465169314577239799215918619608634246667012,13167719555614527817531649824205329782929833043260092816133,5796875657428084449430638319462654316847371365659859237245461354257158,2703769857682865580741826779913,42269452840646544884311788559407885,25111423198109535113332885581654124277511383157483258131880725,2248356640289046589891889732377,552514816676287322310941466,3248457433439234608620227500827,40242826352383154955394987140324125,40891873363216485354799449295821598,329669233399488596626911032522881637151,13247584645229734153762334567582472138498612000,40891804018024022179603245971544865,34888131550802225155689387042216738,25962128094038233131441308874840867,1486422505706640579242003248976725815696164,886037200932087470627067274175925021106451420717095719,138078746989083506443804078348705845136505778653161701639889447902292119447122885248447532196367014696,13203522181380874157370691610346478247218813737,4549891071638355204385110300131858758770989867,107066489577462889866352630024235140246282740528980237018569517,3564774382133909966553028147106427217696962097909809114952025050667814723749255983,1747809876437242430098969665973495267433265,181448059778641439907432735099429428018,4415972265571236923769334239126186433024465715,4549891071638355204385111628441567045143862068,3666789719276512315456063763177430312152485400690004678232143409814326,204715715834671364975213941032007899959,41378651200960041708103350944766777,220665883629064880959728941110247463739,539746387153924150805006531880291308184850249113023757987965147966,350926333013140101358080030046031256383,2444758020084025244966810281832833686608706,680633860837907818989672339316824378448708,367552231279353863301967535967615490885,159524560086853817837866151363186268999,142244596270373913730397472127357164361,13143681514011552953858130199951982725437948920181880724300,2700650360008570969486398046258649544170317,194748884720298308927348689736665649560902680288079,1023782637246374174374468139226923248000974142375566163,26936109643867417779956117622102869,140913745681813451726148126357649234775,4575734694490635924503364082520,8762912169371864912962428359252826,388070943804739122054142811,8032388858218151860399957738625885,1069699889406013868998261840736,343615579006593158382684746884321712993,1676260545301552901382421718863791123481600361447824227,1486409877147907927196495103754901710281573,22068044119972070678404813124016999,219341036752613524056229324944207616872,169496529740660502482443517802074086249,24015393153007870083274670648597355,285804709479109633116561196507926567788,40891863459698680045194425459809134,719027789234016330381244598819355520351209695478847321378696130225726676196202651922397285207587877395336,14318020388172696730525442357800960131483147149,13634588975388199043094391367419139333993302822670820973479,172635677713457689859765199381066597314784982738626410869394052364804322435400156631747084458672942782477778886865842574503025582,26611551471291883068604057329114060,1785944100680332035586742506786070125353933,394058394784798644328440505763642795237211881284940719637489397402762183959784149887874102413016240196928994233392108,403908896333897261670786120771808117593934283352801346119549420222613598666890993067783549068708583105520949860080639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5227007390576813750585276459189197702296807096111050346936529050561498514821063372839515294588960409105261436105093223314577727387106763611360798696059895242689155674817119129115443624184230477643119509266953578189796117088046966308889828045179134294113081290781155427141244153508580121949251801284585130976973649302987496791875498614807791125302480756294323039094044063196071519985877111731621221289118512043330470227765705880851917259627868604753896396971406850860449476358522716794889538407290816520842113701270740242420640278921737884258879808245725702345305118445407481633285538669727131501116336720750270243206542841335368576060340435054250527246427737081466570520582543246704466537171294206617253899519770138163084651673949521549930645987092044746104811958103789216501308345395338322045983430450192686955575292096053843385332041676241556630610875115139170849298607438497212257730008439388526403604968187967086870292350308722293296349807567074475829161525523763346820788491093728218830630560423205088968526085175504716703729274568207505182524494117618022933210810995098095061612699806184348760603141430285501114382952133194418673814272396672526313954381935664617412690095984949453753726189555175485732991590112602044769950949227173498615102109166140511235274238291991352856592993148535525968677602636002175405836996107020407594056315988575509142178475403727873166911348900999692338198431896260039637852899615550302179297857967952433396310790244053651239347314837441056970336739374704393832148556451478727642976049196319444989589454524412009738145375436125482393335458494997068601887274705180381694464884816377052827164201953915672614111832088648379753810697804216761317633736455306280422649143639517638366528003758193264494717992356131758297164219024038194043690862142400683847020113171293466441282349946579757067651082405864828398403509257998204374944181003859961585288070093685893318371723140642737102967917182999413538517258132536598079531988287762248329208795758760336253384654638268096530924206492775654531057475703974083280532419070508304370219742329012838502315204121898382780583728750359088502100704887856187384520306363656473783773550916092668946585608392094863651361040889345225320901078809699891994130024413256890415399240200323005467317383993117441923020448618459039799960990561139265469189813943605849657007891429286387931965084405996753191415572653900578524060154708207305337188539061572291029096700989110578761527389694291458540705576936661292031703816164267565318343066777028650252332558093770726781422979981321924375601826391376766348119332347372332638926034437061102585463951256859300297440945655849441367753970966231132370852290094440895187221047153852808338379445567782066821592242322422989157869484079860432145078634845205668262529389653164195328077876030060682406426511247309681711474665538527563727899613522275167938583022793039319274340612515167314444403850712951921975191654756392228914860064914087803182983178067256127219367323886181431333036208090612292188657549110800459541941754823749489923559453132268254032802482756715511395088865846471475715970434039808085308038961808665461267935354673389569097448792900214369335104819262055984194495471679822863735340909770207153912679808607581017189238502263586020584458515771689688747778891284332422739950352857361921051077209492012508439189498308902842648709044186962343825283906189241727941458384460677034461167958743989194026282061495512538922042798015359771684617762043480965576146754277531587730720820631771461703592424407292471892812354604659173027182474964771718067494241960476)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3288099321908715335158465961010,571203542558136666567694392401158751530933178571330976150559263534985604063137424470916033757131982347316,5051103673118555361937637219442,8511596062154764362620722269270724842493733261985621836326522835216688786731202703729294189894819,180786690877151461277913056608268852388,291121297022968533017237208294028418214,36429733326342539663833956932295849,2177964680067388825655868675977414116383918,1481058415947535167675331137665250783141041,3307908780684068553995091123378,3248480403915251002112605723827,3248459852176353591022632311989,40891863459697646811283146866957495,126832664939098858635389399105742010022117722281213929290969489524139462814713981765262537,106868932620058592285278143606612802948402671092047824969374922,27423036036831769076487460338375884,627198254804726350785742427515088312738620550590106845451266905201295059900647012965682257207292556582094,22068687851214777970012095779478736,4679294934584251287760291453176479203300986588979243697506881342413778105916455421333483456550356940883074257,40891873363221060489675868712213850,4549891071639085450359005602841166739734109534,8511596062155553586717571667214727202575011017714317406979465170777294867825337979359111839587735,334986226650931677818183599426451021208,26936753373896624423361109497650586,609280296867303917101282889270540758513647389223651096652256505157643663461380340845549060426057230949787,329669233478722805394613746869342838172,506646052782286946726517082553632365956100771325606827437520147064906837400991,22068687848796336359231651895090592,4536115777825301100790985170338,921570136329438242433468261916099306944085352131808833627187748260,6471137617292096751133777456745589411463418167251852678410321908866474,116933601584033242607243033996187017525720796601772,2528847396550562011496084425170081337576063028321014897544573901041520346149240250142515947016246554939635850174441332908722881666479,40242836246230291163457577316523441,335790654997744157465363821150843129335874215059603077342774682106464429581635805447272030663960230231659341258051090252891790782,2700651025758472938690081951870983779818943,2020969479665910978137331827384321584630834303935102747796737932539230032265571424682352319944,38332820853850291905857201047565398205276855493953125241301506336718824936392107913906406213006979420368840793545,112498021908509621475820009054942105973613061725023059362717131,112498021908509621475820009055347863115289884623480265897680334,2461072961177627450983056458230886516039119,289791501060241607873256039778228805073,26611551471292030678585439728967122,13470597561009151205735280425850159129778658771,121319354978374359577964099074269142554329829449173,26611521761939866039092088924282327,36348603708481443163462066356264409,329669233399475295786528078589718863323,61846441990025262051561823238542164794096663125356203369710350406073621981,2700650360008570969490235005116350801026526,180786690857339584946068480707029900767,2700651024622568861949056900735418999676384,343615579333458902830439810956124036577,354245508532341465924518042068999904738,125703770752719159187607211191646153839816340676067,362234426592839871549864998254004542948,42269215107799165185404467014704613,61846441990025262051561825065642278804725243093669513536267824894775303654,11010337026267673727697465873036960508465503293010385214958,13247998487750320754070716597411182969561193973,197408613454277369791457467646409612793,265100484572115084376351875589641354461508848309435222546852558978563637560080144862911999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11199724197120001924395014495315779749184377341537778767376267099452441999001670869616122479919198943988768814578037061119862410223645418682813987169946682107374761999958088057903699896079793603180922670017747370101692822344099239809060573872271143530967853975789002728466302015680852847344572585045953738562244847286459835588759385815724975856831123633982921527294485912935367499005301966001342126809849337767104240116869610359814708258995128134022099764548648150297568625418854265079460859139432223260832756871885026667129763609031220704280262426760362808944260107239405560282191120463554248907267927051090729358099096600021549381967551313043440237723042050561898148733358103186782534771543125940856598063690327805748895468486836734054129718031548407615776912676700429989124706237629918360398902923262203009075737202790952053914806252185385969235013651862203828284805782690246254366908175426989383760861788352773454693766045387483843056692836412032248804591511293767757405713118933267281435593578919969190120188818403697761819818817895821912874507801552943342335540683338844721261904436456513498083685917936795153600530428568389081882152720883573527478806664477751273226535280198432901942875163225853111870142770609293972000781063362930240424098227440706048763117427105316117184397427848881264918374906604279168576267306633715586424913610960672309417638544833893299171789138428655923076571607885879207101390823023992986749113478424271018683032417054222867439549974383624101413343312461489641665027079588139676910992063430085061928614733748162817694415901755164544848488534898004994488721382184562122016297387974410462620757798665577574875979871130240861418311576501997379204602220695679039926847528232595171556221639713565519545388571114856258850819805962719046020455183977410323616966434337316854265968754624070403963680247724835083808223585114779694594997683880377760001860004721219956273706818689720523539053843510135973494497201730723303152084482840000198409171065063252068444989922463343759894214433004011701319496905156274003782905086662749640770952081851117313500602290729057156342607942347253891650049469765287137674528165186928230057519025215510784196049199357327857462090723319941048861018481329086096253502838174836908781302118402482672962768995334719508349949598563647878597883163853063496181146310563180229048927013424940466211406292778349545315348982141409191266599689685716429833193988688323958318032047468540382316204874247404639279149226590237224423072352701162495389175996025685517239761061080506209253474511430724747004019544283935408164806042811509105485506618530335983166904790711873244706264185708590393726029481234958444289019082998870008993894100222735221228961017256535504708677751778883764834516117111525566603276961697317005538885938997672264957753263660242157034949793577092707440903224398965785810337999858988474896460189768104936641596714491512589395344851700042829154141189531173202125385415206690708874942403572681888895029801024435679994613786048042533054420066674486427681391349144307856825244452576)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [135892864630995381777463826272318978345861301526060485783807223960438457907108609925818968302973722160,180786690857339584503274565343962734129,360820133009094493633250052875462015837347215210137984712465021923259334033484737836823875698721384619601633791055050162143600207,218001829652820687655492902081750343251,9913353851761654352623507684480198614849184265996863521979217894003324399319330332345723112234790,5516518345920857878089835913002,80356661767205336419247791762621884832238187176470805066391340,43242859928264339102089824987946797,43242859934308968200162970861477678,204715715834672573900997509266607873839,329668746621658106478640128922217881393,42270017320750506637071800070217522,36997581385003233888797828038532916,303084186705946492017247991068830637878,10348721929557946407712505632402277769360351036,3308045391662868248526655528765,24098196608470085410477897188941631,1110994602314944519908948062958610640467385797787812775305495630553516564571220669910236108415607112834930,81210194753631472456691765903900374202476626788881510623139188559784311776563005398066008602739580792,665273915421749022365219131561142227360449894046114164109657430020394613463829796977649954461921369497568,2967459650111664072044403768357703108927457,60190103759807800357692851183305739064068024881655518824677804559957794797,103124217160038494074864593039554029980396157263592902486629305218127802919465867406599534538846450924394188101444612291579068727223568178175419411963903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 65227386241586443135207422689274114963881404990609723558922199251480217668306961857340042075981745293808587247906274670621704720928484288541766747516090684043860286044329563001092166118302790792324119100196295150118508883784475154808998043107139284564656703442418854467669893155156433024985269114017425412373769929593718166047496083700455442342983750893052168408218347381544480768150992907626607666303739906964352132167021429622789031515323055646748040959985431394385849580152592018369225586495480104389116368177901050843282728383839015790756766417238606860493519285182161143889599333641150081579224440815165571968518187310940798749772770683850677573619583956757129057169888007731242701410502844360052908580074154741815479493966629070221749305338970156050910811531595943762434361321157711850758416287565633387044372741598851188665574787009988129156952321104720748249568292871049664450268671785511891037266258492381159891865309138380240910084456880502491445606480339667404753246830311688838058301144355371607684299037031809501269033361697463432813828796949602516022124386628710439450667493618766337735149628091227738559642113373796724994061255885956251611826908473477109776532787879406829426061169651752536057785068552154230494643669535842474345313090322502445776119501805000322340441733723962037486324585522727095139005002096319175507756236334111766596194306681014900219633881712438649348771078347765491251788289801786112023319902551129230755085305944478462923343794786619874344809040073939919679205711558381535081008800898242252311303195968645205864275869831394134367341041011630710972608495306630938017305601018443199653252026947086792339607001158117587450345921033734425394815817386484862142077997310794422272034292687816930852684169174630215026154376258707018339108001459890966116260861221605696834086843849329731614095217121124792750298200835024168082987261513595845759747053642597139773191173083127977018532679941784710440463856931614779689275987155846093646529125058851416900415571526249446447283459950802019505149010251472584185275685911400887997403710807145563469236036620911059822514496068817877963073129923764765116495988682338828284888929451402709437811615117437152004168719311324237103240960993915031598718208239385642937434333186362588333657757504714452262968648798142300858170811407452047940163732077332808060856339564893877151863569333467038193024913226110025346675487719396453737115497199344784385141311305690249112610022476124628881771611399359741935271931836530878008253368645262654835353079612472903722144713791671017729491032254090908143873403113291765450020752861378077679144686277050600234462056381826414196816516960730239038650044393274897814028098796016540170431865338528810273733708984751544312408107664851510955595304150377642815039815034821176453031362320837254956642321183878996120847948189329)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5051103673118609405130481050035,529502791084904665800430684305305177789698297582072332036244807227665539302692838796812100358027088234848864706863540,298433754543887803641989694055389634999,353595011656118440685056017081438380472,2700646372324643035865387904038264422965689,40891804034951787901651199498920379,4679299420635788317189412674999996993322800719507953783435164844404981478677838186630364939222389449625280956,4679299420635788317189412674999996993322800719507953783435163016546587686121402166800413399752661606894510525,571203542558079628563160726928710570473974697205560764579487896045529965658886078869312958527656800919998,4679299420635788317189412674999996993322800719507953783435164844404981473360682774957749592971061157192376767,571203542558079628563160726928710570473974697205560764579487672918283965445161586931374949663713345511872,571203542558079628563160726928710570473974697205560764579487672918290611585120699633964902298330633183681,571203542558079628563160726928710570473974697205560764579487896045529966389132057599433358443637119230402,4679299420635788317189412674999996993322800719507953783435163016546636690105471070295977727582348601559458243,4679299420635788317189412674999996993322800719507953783435163016546680248242765751642561201501216525464478148,4679299420635788317189412674999996993322800719507953783435163016546571352567789961754165829569902777913680325,571203542558079628563160726928710570473974697205560764579487672918283965445141775052976907652756913889734,4679299420635788317189412674999996993322800719507953783435163016546587686121402166800412071551059501982523847,4679299420635788317189412674999996993322800719507953783435163016546582241603531431782578805918111335878599112,2429048211090896484202152269330238885060575961203343792700366993086478734230307840123546081360162740127081068549677776148481343332809,571203542558079628563160726928710570473974697205560764579487896045529965415497163623869563933008741900746,4679299420635788317189412674999996993322800719507953783435164844404981489976925187909467007506220955818107339,42090562382727727232096681707139919527565554077156600036858089374701590771436115266134134918476856185859115950540,394058394784798640500684816670069738026166693088148675836876834912862583323294444930892589774268400253367354963108301,4679299420635788317189412674999996993322800719507953783435164844404981489977655354655198172493593270942802382,48102831394628740295493752034920622317647301402361898905868754261824045815831841422119155776452694698259296395727,4679299420635788317189412674999996993322800719507953783435163016546587685456788168905536283459926714029810128,38332820853848377894415668633599975369301819138332421444533168604093188619464569754918300582989208614258801222097,334955385490206921682266256519854317318547085618094629099005027104692728246356651779345959698893757836274977076257234,4679299420635788317189412674999996993322800719507953783435164844404981478677838186630363611020787344713294291,160033171213465310169184384862070945954393452640981195152075474943810698162744354170224773276713717681373860246443053698243032934626592137684,24957435293893301885103539825736331769383556458113531337047009203733873461732780157687746078874841542882275938161797441364437,4679299420635788317189412674999996993322800719507953783435164844404981489976681818806099962027549666347950550,4679299420635788317189412674999996993322800719507953783435164479029572145952108635709156760151634535642145239,4679299420635788317189412674999996993322800719507953783435164844404981476683996192952989801665076755098083800,311059554472669970953502654434776850905,354246563187936337726579473214343553499,200727545010089185166370624409654501852,571203542558079628563160726928710570473974697205560764579487672918284630059159479389311401567243217248734,571203542558079628563160726928710570473974697205560764579487672918295929470738733271397160708096586260960,69726994941171829658663071908829952426225670438132545937424837572923327011352164572305315632676708860,4679299420635788317189412674999996993322800719507953783435164844404981489976681828709620276310591865540944381,297767761025217561029904055645313180158,26611551472501694367971826263663103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9211192959357083558673533778050303418214088008301219573186446563481064897012457233332185646976240675177997677583459983939222961444209259116690161186742829773038141463670525391587099493185240695883568177829337440338107598057353880418759299208415190180794483671623308785557091563964986876809130159513025543910040345464159014344623633071010617469126297929965068249916417563284805141821796572349960199699583049761456239854319282151274612548181818487673466414949806031772307698005168751333056746833790016510463692459901241835639813090245306176262232023074963654873392372337852526893321736539041854349216070165630248321445012657367566457100485588428195355780098452147752496700746005310797974090989208388861339241420295582101675607313954965377573338139669487119316150953843235605962919645428249532671712273381370985175647518181387236579284148284811655014221374115050256982000543665634686262619814846701740539590843121830289869488019100461750943997529597684244515049640931468257876967051188043508974487494061930315208343957285304897292423025023478255072604670049756040801058801511528917746102105441571720785502948062295333926730881665823020501868798527931402541040267334999746561229882529618682558118606656515799660011728364099333897493714073232057637765066377959502724770899067433893901407411251414550816336271655257439085346586122507982388944849139082704850370798943930423085941696344212912703460789542670674599092784039739031408047958309530471098713409500551063904004926343952339854305485094331645697603051715682379358891274849381480280506948241427702694408415483812948189383992772764221148832681079703864233037950782096621638903430643260148759222304028714974932005918413547520892472043824023775033030019747471913765112555771192686131692742566212579912181949547357502244385509448013238316542571482590000865932834598921209493574448687550106286078564379596210047233583529907958778712286181358823245207714370002090069645285116746717008584553911534419615225315656865823263537624846545683530673239175056126081557425423449458559396238088885465375281992505526192156962344323214738472719680387857827629680980059376640047617941687414939828734393525675256700919341990150914731335856020820428398865909594642279600339149834837734603170133675499843117486560291142048909560866548119948709381370135745764869574474849325746190293321919820341932178413511562059273408036175724023020545306262657653946284311778491512274155849739258479062908534452256988092141968237417424002701761518360100045887943318887391466884210655679546015491918031606143786244831991582102663515016276737002368406733902984560832736221798176113662913795208096209153869771577524296450777828877686783640313089073944946946986242048215170736178725933013645307371388598014563339883026735622384591211982679942598072961201959115606742711497523831356481261337928360046634251054048697021030184923987522126468417273219579222075112397058816551460856146681732299853571328944467949535660)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [44045426392711730179840094345149171855144923731706296961970827872093925397578173138389564780613422614112872182368310931858043,194748527886597060954438363504550474099199276327549,38944762031595994302880543442182782,329669314529127012710233048909237199487,303082807343626236128874308040336614016,319035490404374433523173837592878129794,4679299420635788317189412674999996993322800719507953783435164844404981489977655433888197127906152329567642244,220665883797433188340466011341791077000,329669233399480131637884917059992167089,8511596062154764362620722158681013740211666970998920832454796814806681252323734895840559282365109,112497825749082582939114511650876170894565322913915353217639095,1595382863628683746732840535666752228087485845148377784,289791906470754029510015992413751485113,329668746621658108987397322946716902074,126832664939098858635389382648687469997629687454019746288351195588593394206306216198644411,21696115886713367581569410883856090192613504910596813965337280,980516218044207988565208048321,571203542558132592495741723425366386634706866797713165198007091642614117734826772167300424006529418633941,4679299420635788317189412674999996993322975969034719414615865307893760639994188899969590152126375850124878599,1005715116232775269332900767605909022343228167782392540979648314795049618734345505651036777968667958813695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41403900009298635137467408166798824413455317912191056218084993910257150179878025385837294391648737770497551750978019916788249693809276082492291632010922196138132663247488480996125589816561939063885540429806043291302275068685785228962578825246203495403752487459226299140887842077361511556766947860830468302249906420275801193034328349430750596323129940529694273106172533555000292535556057566094022339891133405499192810578767872049030289504194309138530943376820701205855825718281169247465230102815435619249327217518677802428137050316578845772753433488341725098949751593430134310144265432629096087039883555966925336216243386874007980788764812729054108689307787891904340516875235904778620355124502960816962424921966868343320152458267976404086063985179188857227042593329115076362174916401668871135473264529152329235884461668161278041448782869180074889145601453485079661861671543497812790283106487482932087596270141869781458194626665821634475719314942286347058575656288500945422603195801257320795927085723124593407857917264443737030053766640714180106891019482864568439497737315371302370512874836426842061163927052356480200714772228993395761971402143459918970390688022795883198622495309621494864943930011923132594404339545715513162778727613526884603236873699530831976113955028669589863263433730494095264767281783221165132421333379264678973380281116723564753951821240748091912654387210640986646905604362298753064499680025927821762348650863886803871043905136956082655897892799621636973119328483934359181491469500983249766513414173057372464940514195562371633252163119738507176052613245447862453739272507048910982150167998767872293397026107629729218546532662501590915724791770266131180483404335398375195956202980926225695496893103532660793128089834520116040722323608391709741635246786167660528567861174078751848239281369881045474333491766150878157374497666099806270432607738834969759560977695073773897377995198557309955962856035292553410909108727110292687686310947082676461005095327990761228747243329519980307695993951401015670274088390714323553105250881797171189552747095957307176745294339923730058629230923039244580171606652044576484673295509015861979144464528633447752136621965711737784257005243521678308284429476357659819915662641206206091180000511279311347600967121519881591926805283756194885386564598618211038477600229218076654054847189684052738513363451044730952651725169947901776465858637964872467897438509200575931041917484432548813293809025148465501991682963478694488998478942553273574146299086488525809542765509907499794985447144138306493805642969601326409990654311233942123620502003283129521360083506250881002842615882136033649853002036808722452900596630647420321389439422671293606305583687052160641298791555482020492282765202095255881348283020419955318548412470585561224012318023034912533959486910639615804546075433229329378724272126560832)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25962128096456822784548699386717186,40891873363220617479515155763832089,1069691426925276478632840242458,609280296867303917101282889270540758513647389223651096652256505157658285294100116586434895233640185308443,4991224191936953688893709428904269893743799412520149783775285290251536674458820689226526621484778624225748252,4679299420635788317189412674999996993322975969034719414615865308116844313899483612660925364134424879669814557,4991224191936953688893709428904269893743799412520149783775285290251536674458820689226526621394702233631827230,7339766774710786957524906748683187059324968541748626730923210115840590328414983040407936111118722166675318047,1747805223165612392653747998189517231203616,4991224191936953688893709428904269893743799412520149783775285290251536673129268353151317978858871602804794657,329669233478722801114410671000509654306,5159836853800137316764074812707,5278669425574825219746456315172,334955385490206921682266256519854317318547085618094629099005027104690900521870762295364484409130859760492253716522277,492563410275784838531382518777201732386712083001949872594024698272129435703621062308817377294942788613610302808892710,334955385490206921682266256519854317318547085618094629099005027104690900387908398091762828744108522341176158053311783,334955385490206921682266256519854317318547085618094629099005027104690900477269271898303238126059423215195530704561448,40888108580347524619417267641583778969549204787365067028687137097740811553510333469158442346056366923373409838377,329669314529125802308349581039601460522,26611551471291587848570910898627883,200727545010089185018760643022959125804,3046561925524084702771428201383829561692328669203311930791871240690170100309177265342077664972114558719739649819465065773,571202994944366612275426202780331933996702464475005334168320476336201625369644469458293350924748132033838,5416986618299176572182135253804389328010147237491807103532661406585672594772435196378273698025970970925914724181997626672,44045426392711730179840094345149171855144923828050743182497237845112504335260926436137523095870757170764363994582875430298929,656327998529549392757417177336650667416228709042828428484458295183070068676043407910865108233499208596691079124854066,1664287923620950975713233509933789797460869917592790323,13731926387110321368124134350590634615138937980970755171637,19535299220393714620261765730233269769823419511838524798837338249976891865569379171170016269130092490402082549614630578398796735087486265,5376638963954068625468761516741842267473745572718053828365579574230215502633920501042691958775861054130157856567989478718,1676351158135453029134208657396451941024630504339285311,195846304571209691234776208689040940844425784272192,112496354532402129203304231190930091179697918961329848215577921,1676257987049250370530902331074298228421572626120189250,7549206365990832622698693849949424204227066399289010705830261705680196,81927092120364850576379187122506941134470781986249246775738231484885558866215913559492245597033197442963318351174,609280296867303917101282963386525452583861149986857100150564616950940715882575915243879404002838864569671,36997502145959058812128278385796424,627198254804726350785742427515088312738620550590106845451266905184961506531830881963260321137934697866569,397747368002151592428152139,38332820853848377894415668633599975369300383494209157393900855431550047738120100101645534213702837676968008328524,2814864261346811340001456716493312160277837,343618013054247860940617800219011163470,48253138119926265622078678793115139887399345085492031377594020884002107193433193700704862586427582915046954607953,2528945550636690764892710097158281899864375063568507611189071426441693063199178705274969648627499394258173428473582720262990423237971,1307903929471679154482622036118108604826571565311910447020939424475545022540758384555174503768,36997412994932236559293701442217306,388068582621497687231538523,5890275649405061721445151219862687974536052866881351486522707627084731759234104387942104986142363614812677478,42269215117471162128214846781695335,38483200975587119394058444484736104915345616977862808761068390547987128886340840994403419132897705982193765033320,573444380992459049732363886897431227759676432117322938306850890890653393634674774092562642361508826293609,69726994941171829658663076432841902250946007027096886543145309255511824042266060219081160061672858986,69726994941171829658663071909492547055211491677337475120173500412859275734999863787717843425599530347,69726994941178792305626765931826721335644456682467105999099514560345402585779238335512137511890691436,571203542558136666567694466519857102025507749806605837989306385406620425701343165782407955565099144553837,573444380992459049732363886901954577087912219965522057923606847612476415509344895866453433197041289373038,8511596062155371461508926609528563470107170511662257610052126762545000485785415781567486071252335,620629850749689922313453247734387103792446350869080522926331870630403283558650390940124005387262713518165917775799666,14317759063947273463624428474746132925394789754,2706138743538595536862673699914377757238653,719027789234016323418597783364537812966734551627225908778108440187343667812683581801147921222433199203797,3179247645980662575742308885976,26527453311609280376272368636965524225526295887506267311684750988927962091672736396175031631211751639819612928907567735875071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4986525945578499124780195850603408821963130059591756201243196997328706939906415025535124277696564583979654537795219346002299554937289717654505548933636944539018664008976549573658170020263791260511427379802043624972315204734276242881483910009227396071711821212992136614215802432795093895697003450879871258269544086269743843649201227797484000910596942105581071564098854406224570891629433185536105332420971696197439432415397484097974936396340827147623420136050996504200811224151597978544690245848371042603699884833373091984967415485346931554775616303234153914511483188769716240393459283642612602171170540333168757389964540342365855346149917246268356004771812284580854701416584110234767098588279719752235916208429473992845191501190440235876239930379233588815887028140076393150810276484537309594373272563098502789003996534371989945957218798070451228685107897110342377497315999770841244548423081019566552263701127203466789055426230049398414175668123392835103166244764702366363130634474708065057193227445037935512586311422948966870124943577978521358317435520114512853815111766155776243099322396450751636738676988110042270328774535368136347429484010770386798171165024934103952304256024120992330886885041602020768429341435363881924424395667373344335971576468578174538520251758373300073432100294127887894817430275257402334869168670182424705689735887717645439231479629139622206957589089059901651165253327270718635488913163484636536244035576112735033340778159387851440114911036714290432202439256481829154302266374026853731895184715624089018746797469390725881081574021719432512974775330539298961979682260271348662771105373077369241210017373375929148781536705272780423168946070029052124894689087642698411060129403338711995171983857336971334610426170557737004870290601416670610574228413861181578088245463635215873870840621456837874853307055711709673669910572085359266069802122163709743321370310257586981842774364823212623157007311913932103879544890099294856947716661642086490408856662512306629488910630508836579599907471938690125780423832947951435870633210470632798278317231560473374113645302069477567928661090170429363924278052730488240907493922039021366259781874532414684136495463173283438080575254089552269610014015916376066611803370959929560684404266136902983027868032982043201278246980887767805690161843192749909075941333179777019108730738263430971238341510221500892568686918236226355880680769893141300234144052161954315058108903642557504667508666685100334999777630864373580912922532873737101582052708283787835220293293580868181970527940657379586372230686832383184326857815790732465112829484248725697229973355289219007794768193939999961196740212008031698720111808027440668417190044832623593238031474647428264342732606343149164353718160730639677376882328065451066352937960055174061822953977269314252808131806651906557975665562466346752756587036494580041516110743961962328962020945262148068369426273357023222022110648688563340937312631997150972980337286655603570357941795484528256916003553772672343771135428041175004462294525182009298055072365745076021330514535049291572977463899312374150)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1307903929471679154482622036118108604826571565311910447020939424693461155671761012802474584062,4268725568290195028201390712831]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 264607015295326814404969578379829382832809732620270268268190420931823646964762709168367048967255833987598611011274366274845887357456259967727440834646322685775698515222728640854651565638912933847611471748051641254826540606964427903730083096861185964782595437242047357350750739484831070080281723971621461157975693252142679823995057939988346717010405791713261174904567099077203020354587160300448017300526989534894977939392518418545488919023583916483492038840944091603824123978025098982505732427192524197883240925238463635786910771213234539458089298982712213639422043684800390703124581166020006479410999630804051840354944552089227839531110074243756585561832623919005874471460890347519938369407377413737210376705625148014334083872402103321048204482072190332405784993541591504576893901328685960180771713867462720357214448894865593083460309046068358739057819746206511948433056448877809458858217111092501030700321106942203056024420324066164010078406779257012208380520628861112585467364342544255485057472838036738442455240413121779378852252497138337530583693952862053429539780675035629015254672929488138565285505494705164823163457938002562784941136514943879403079928436287821511579260765146230644704965206021372622911782803677778926287811190911449353577663360477425908169403079311622015769649631267170745322318846821779405502727287967286518761616832167067448710976214529677011099971157555525424035483606451261223442040949488441919842854114397921542535053994192038566792539372129972505904795896873985624138980009247080941391591259441633874780017661024445194852984237308094282017662860204316866533719729046201537758045248924123285918805750138323031651964207360476559388125544254131094799005991317818027230989339221979465210805422946370618607375292699371869230501259848800613071540006519851877132776311438147349242621306380441019972908630861749160530976013840962220683759326517021002663052304695602350001930504108947426502227677890727805590460731542327916534210247261134035570783684808120391625766177316330532487894629176207329369843326802800798864974019955210042644256495545407457053302173217517399269944810486215799834273406318281471559441440961124034630836928705423111440781749333360480697944086009080547057440897985941037479197642267721847572481232939737952400724884589426179500172095523520107995660206910317662762867306472546535062519805964618326053522994328755175460471605057820519981667494687336073566227946694323648828474339770998175367888502170145323439810471828071572945294136759782840802362584655146607682621351238223511675272695491561216397905531313448786440577568486516872771661199405112268849674594673696391294418204615974695779769653856806019617612233525605742102258980727234175577328485529128284506798084170059370975785962569773502581351755940528)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [314022468434750549451431735626284932783019066515600520249336346792532017919142210730592575206972944455261456485689347,12948081796792626503042665551747861256067642882129945503748,334986226591489999765774822905111914562,4679299420635788317189412674999996993322800719507953783435164844404981478677757056991949004212968776446093385,329669314608361218967845431165408782437,2700651025271695108202441393321888502425703,204621336309722945621448038459299403909772506572904,1340496505093030931862917167132658655403395059610565427031117671883131256467974400101408942456,319035490701483669729160002654647658873,4679299420635988574143062348760339483812406358044331578494941335839581894808656678508042280634211490712365444,19535204946916263889429890050633262031512285867743463473560236216564484443908150382022607829140772962978730098632713093996747280433129868,8511596062154764362620722158681013740211348193966757723383421792605998243408134478007471179934162,69726994941171829658588955923914864559811364404975679269956991324363723612106979707385300379550984659,37635663806839132367316,69726994941171829658588955923914864559811364404975679269956991333003705644156651725537853037690857965,12388073889355621576785491921901954064487135013833235021399383907990921954575608448111745451909302083657753829913984595148717097087241938483749693951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18329347941124845061159572975814487782206276411194640922192605476721968110412281538382104131064094801358675989843166005258032496056923543122009463459874371289662951871467931414770658204221556741991112480857801449971280772611347440473333236445985298898505463896375573758447760686552761335535960357151024343858048179621757320233749480966422810324651109809091882599069855193899752125575793213852407074843832633020075881764668796947890417420893445233046000195547282473800645993668580892354415286587766687498813914084649161041227604661075196888814541081733262373572388769881733798292333579022805488532965664500671057567992357536961278155234110490166344632450841610406974422001834472994403174433666265717698534846490742874499796295997920199348625912777564379596880181743625460434800162098550562774525271936505642703988907368084175271638215483996314154083305461753263527666784009546645711732059444765816011797913133478782086319731574801313743646731100355579814490772474343752754925268631069255898208633881601898142025557828654766929569779821322387992411252623845820389402490915808085960393631946566820254983441716880707189498860979322612887763979270488289077241034843331760832455344995450409667378528201865733947852585942821493958428091702097277182847263626583467817461885679394396876184833113627932493902496556209172411338421704975405645777123095456912266549446447727379178434555099397920308491227856332753338179464495658803973005164923083574764692772720527740546158084797892302935205970769534296869448870667888137427067277615846151983321259101284869530242410794650535395957880816471564727976035313853884774495922655191045987621815109986289124919111787783749692699765418825508763498442977992107042000836777332288770977535596152797015057187230885623533354233599501661618687999761443880893698344410591002259850458077373052665211051030897520439931999292558909239285610962700904569770959506142139802316425416873217530325302751053018783778245563864381370263498830887821434356785847512819367091803218899032719897249061184615581291864891268088896331572215452144138609712972911046604826566569883375211728528056952163348024963670862152099926100843921711450913396867763464091629257826687132178988529413213950708940496700639107369553924095893147619886127619114415031371614682287470788567778654819094925992325930352539771909330382270115744795807589238646737632490909880623242429955458685009268976163638193278202017246353252442713692498177842578533732635935320469754404411366565415452022437997231679085442340349409569794921747852807937948826264733626170308511927792351918280174367644684083155498912504472738648690596173497342452044028832056724888046222220397180836053182344336903923282366452803251737024446673126764241350828718170342332209061832164788443256881186897873874867236682087375911742816605669742039123220570092037270624365348765273835552004473161435557478720865081)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [656327998529549392757417177336650667416228707607184305220407662869899353661077680112314123558827256528106670038035112,38332820853848377894415668633599975369300383534652369006539422481045454022851113130010352751797765944590297311916,38332820853848377894415668633599975369300383494209157393900855431550047814353320718947759203187122141964699544237,38332820853848377894415668633599975369300383494209157393900870405366099020410923074081403198504636816821363780270,38332820853848377894415668633599975369300383494209157393900870405366099004074710762476064836068236874210527521456,79967857157704109531498224772158347105080562225949982911625284152807079997195998270874209999320283723049023417009,9853441257835905293508649726944694208232517168164141268341261141679138952994462233702648289471586252095597234,9706657346412540716765557189645360644021537008857371276422055455958375888924799205986167102072538208156101299,9780049302124223005137103458295027426127027088510756272381658298818757420959630719844407695772062230125849268,4679299420635788317189412674999996993322800719507953783435164844405035943132866811407989055100163553644096182,571203542558079628563160726928710570473974697205560764579487672918290612315366678364085392306097392560823,21073691127130314086293073639844467322566485697009476657986657787562790558674651277122512775938831605798405455570675093842616,38332820853848377894415668633599975369300383494209157393900855431550047814348667771895689282804122016129717742265,38332820853848377894415668633599975369300383494209157393900870405366099014966405203326580742462077013514686409402,38332820853848377894415668633599975369300383494209157393900870405365608322338816749927225419243845301075060042427,4679299420635788317189412674999996993322800719507953783435163016903524852484996650794135264552665327822023357,38332820853848377894415668633599975369300383494209157393900870405366054418921855565379169262310571252308078865086,4679299420635788317189412674999996993322800719507953783435163016546636694758418112462378534331342367454505664,44293322381008073404447062585661460995080575487817902419202574463943025793053305572147368784862530330195173273411789047048897,314022468434725911711053157446450998225308741584561417370835881320897755177452605383614977280336965337416071345449666,2572472061417274668736947465801326577461729211060727131101886936958348456869107433520968639910161516212678871379339225795,2572472061417274668736947465801326577461729211060727131101887539805380196888907337577760238881512751667877760538364717764,9780049302124223005137103458295027426127027088510756272381658298818757420959630719844408728933854343371795141,4679299420635788317189412674999996993322800719507953783435163016992760501715896345094751490511167586754996934,4679299420635788317189412674999996993322800719507953783435163748278813385485702607380271329177394815738948295,4679299420635788317189412674999996993322800719507953783435164844405035939145020525128480452395956045244115656,314022468434725911711053157446450998225308741584561417370835930360758717799807840791586154596848199698907783315434185,38332820853848377894415668633599975369300383494209157393900864419054901804066110241715341058508692173450370984651,1191613929833533011846217882218336270825275215893238528246064158720409151482569598109731636701663441562317,78915710080621432245403737464796724116816256444039055609548411806498769924091774738460779845889283446667961543374,38332820853848377894415668633599975369300383494209157393900870405365965215939731890094961138568575048103315483343,4679299420635788317189412674999996993322800719507953783435164844405035937815467733486499583490345286236220112,656327998529549392757417177336650667416228707607184305220407662869902276842758303506395516060778435275332873950964433,38332820853848377894415668633599975369300383494209157393900855431550047814353320637788405389868151404224902703826,656327998529549392757417177336650667416228707607184305220407662869899352769015205063864787804906041713919548838750931,4679299420635788317189412674999996993322800719507953783435164844404981489976925217624864096355663835903929051,329669314667792014031366332639757216516,1633829685685196928285573346263609110594806508298460247122721896590162163633894885791818165090,4679299420635788317189412674999996993322800719507953783435164844404981478677757056991949004339091556245023587,32298552723571063886619654483269459165114004944555566603837765884761462484148645112681,330047522103732358644607851,5009572180864874260986595996066686589270171911040731535007473512403341450975022253486188432933798037476715393,611520041609481721311840405667093896861982795484091749685464606051904507753756072561892274635887062658006,74648442579282436683574268269908922956785009214366668662776441168445374481659676826402865554259028951,314022468434725911711053157446450998225308741584561417370835807725195026617177190834279011599013841464601807387995099,5009572180864874260986595996066686589270171911040731535007473512894012306474086650798475241444848136615996399,2145557902413120279286244981133874984545369886724543813043625263529532525822009235650953917165274371335239186286786775673195435807438738311723561647000184459031955600475705365623843839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1192770395736056272402986542422424829506249930679872194151355010565540531805770813128215453189378393504558931413664909214463147243167226561478912964816160529409189780510643741332440733185774492768462852722158818891474262003274320553826539165214439998970733512891038674293858660073733446563335136718284762107784343860941724498459454618499041739527478893979234538635739592032128749721200699021044461968199943442525254801519622143938954470494475807445524990754080185318748418744097992346428972525562350693478986821388216700674079146010688096356968805706469877928363370021751768422606683161076934362665972432384597509085098316578542696348754676049100107161926106148061675445994934304402320451613694425880473563434542201962800424453165375266090865829959760827882185025279218931478010370545277722211801613386634454203903614873382653010137795317162415459018012572300461128460656805602652590298006529033152313978771004623582344554743579582009772045393779883529075659917215386142460969723838135827008958603445204351925787669956540835962114042203079815717519059766725354377636025085682218713666188457273685605293650961144510207148859228069261100627189515714714083761622480253389209318228126738897392610144877869228557173024096353423436473221066634572785067302510070556064279608470023017775240649161501132951226538635713049940293647581691821920895246601038410196337626130537073272349178909249470783424622112171454423615970825865338511275882834485727876222027900378513582352486599680142490206380338204351134678434371802861505619700942104675348029281437618089956415119829189000152035544846100409519373064733604238669501265082626736286611384327053848705485220461311843329851577081347363082554867841467982597872084411640335326456321905267222934134620380806126974953868826454569507818770529699520571822544865856992879431082249013754448981813562928040056359662777740858239464444739285573137982452974869253058584070191396527976939149644825059705537545391279359831923980497862354564051466278779356043495051274594009356937921315326356981149260398009446576850079363105380728861251407702170715406024257644990813190452122985752598438705734262137782192769764021491529772443658505145037545040638437322507987326740825072377476635386036903165033640454270145646499207791514558817061331822272566747844494662792338537868633959690058382214660034883276311129945567246797192566504499511035919521385039983230497786509803799004110795981053590839091893851467222129081319331077918458987129824612328159902325987378822005440997241775000731651213288912712455137780807325367861650322709572869589794839619925777466215949135088729444689936967955035081988155136913102943452853690325555070039735741585023166448549026427585304113420034149355073318242795556808505010917846929604041461501112158678925363250558300759908805171443074837085746258550658823907605715299441857681056454209826676562772032335403117677915953397691359768204041120743607098453745614032506923879782947513214179830559658903154816110863438263108149260715732)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5009572180864874260986596421099624556931262661906125848718428555051560567710242420711588969700505445864680553,330042799737249488999394411,74648442579282436683574259222547510106417118177424841150752805365532008469295783193062756311715917263,181460311869474096046981647209450417621,13364980504385576015721542045759506945040971022011119316439,74707452045050952187026626407266110844850967850356461945557501051819509102768603891493607192246562130134474796537,74707452045050952187026623423204964322183333739695864916045574771126636548575581660368530323084365009627409133055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16338698190393439161639995782843319827940208711534363558803144333536274974708916833623074172713748777546714337842951676423869939707630437081968193418189444255022210662715318005067867901404394742282935283504164007574911361014864367741505371593132153621246758715650080542476073381757077480313376416067110054189703121713510932364773423414731256279752679122884741080791550253308812064241436695328927969874291560516865681072810288615921186246832725455042130911942592860247922544873045608034231141992783600780607522172775998475756417209664179992904789869712222042025926533470182261546944571404514094025535975096546154161261074559004156438405058277712454812438988707990414103929333814129735956000094459666233879115822667407898471531666946725631666343399788788372130303120887042723385297913383826670045277008137153812532263066000287352974523671751941518520482506402922766342445589299707492020155801930508306633487271406984242310687316028041271994625932073917715093437842421793837265311936310578676659851477764244490560725675331532899332406560179033936468220651049036607930768126528368181296416798089237354224480665883204597797141428768797066630082615269153620727765825930088566021626507575341987489673103992433386357514323232637026582142918087949367261168741348485738844766808785309951828360052901459454513324558325078673253405769523852686708354819404774178144459463708004895617076952234056422545018971635091664279361340369339257168027427601552082871742019332891052860635512360140186218248533155089975324555783720167824471533822580292448758299582400381208575215764047015866582102457924775768748804253884829261657996964634331651155535918016366425775435322710646166218168173439283591847365010092773576591809500398915948058934149888629854333007621635405410372985466326709967348054986400818837568206937143992557529206199440272320372753394529746085661377452257216465555608462729113950101240972887646210877585350861110882021116785285652365589916341255626902830981150512889770849161585830420182201711841266605880987180386123855936131913434311845514078521851253634615655219082236251520745524481880308982714347516574585561814476348445265912043647919023723267072451200343746233838349423277236699315087253100527689628303156407262471584422715082645290697181422348613053746747492970480920921523590860532899315794169089462874729317847242136096721875258177161078536979924387333632123430161951497555349274452112254290663623604571597903496041354428575063052441291375008083064029550921374803290790707534562874043435229197615421262528302947807302165135108007476613410306108886728178087116008915210148691703776426446838840991142269322659220155636048382949949927052490356027041936296731592249430417700740870138876590413566089515556867609981810889044520930567932839556055957894905986015173955456)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [555406625929409564133794722399813252525775,69726994941171829658588955923914864559813975826423159459469695506896333096339442836217063763049820015,38332820853848377894415668633599975369301819138332421444533168602265419542981701281974959537640268339192786956144,571203542558079628563160726928710570473996089970058522291975745592496090277746866166249917145130282889073,4679299420635788317189412674999996993322800719507953783435163016635905001126196096790567147014055729152765812,571203542558079628563160726928710570473996089970058522291975745592496090277746866166249827068739688968053,571203542558120370279883716508848775960576410127134962925829802437124931831654583876741166319969700523894,571203542558079628563160726928710570473996089970058522291975745592494760725410790957607291238108861935480,308697191981920972854659851213393552852370863902798375832707821674646006140792100327989910607554066646944347245025694424590561145,529502791048184047197842657027664623768577691852116538167782426549225367573275331843723021369009948126027741384519548,8511596062154764362641529654157029034200091563959214612660572438545998009114721372854907916365717,4679299420635788317189412674999996993322800719507953783435164844405041382333338716094760623909942743808454551,4679299420635788317189412674999996993322975969034719414615865307893717074544030583985756790692655407837589403,571203542558079628563160726928710570473974697205560764579487672972749084682116253063324156556539011903389,380513955154788038271463896635645370780670532713926178544769609040182224442277829226495652276584025789686478018817950,314022468434725911711053185970922910017699760308666260365318953709549611034615986066926553173428143243572230542700463,4679299420635788317189412674999996993322975969034719414615865307893733416073010763747543194468742405279559653,2024940593141418256849114918438209717516688439882320007244860862866203373188455533379030462441,38483200975587119861350440295029339105160953764585900684753458047387258512529893768850440626300009412117959651309,140914395382511031741242093691549921262,30659633407610287249192003212227875037695134745999816426176196333923429597289017094129,571203542558079628563160734350260452636333368942290913249656393245635042834084868227964563191158240554994,571203542558136669054432302532131815636891207659389300079088274003724570512212529670787423242548813082612,15577653234929713199536579652268025,4697656369090224592450999868856516990135860442480122755822252307649507853957266712127136194199389687951503354,38483200975587119861350442781767249232515515081877798665825188694394771860854172872486882297740226107740900143099,4679299420636255609192683970751382324712121189282602074399756271803512319269918896294271409788585122400940028,4697656369090224592450004918826845333135623518016886414075062855941611165669490955364641422180830088379084797,4697656369090224592448015625881206186567001989024299130714661031338421774799729099457068784192779954876952574,4697656369090224592450005222383697414090743299480934996608970382376754899019247646727505090850430517239721983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2015358387697281694179850580775684083637694220465197931423409298889068249265099788244241410813131505779699523557586513653778909184580286802432977609578765550262500946545155324315685625568161391395116527417930098699294967002140652860379833969097742924373642386764321046207546834896518854785347048350897793446578698236884507626636958739466029087130157692070631687850764789685908113769600285817328695974074503393196250166782369895542492266959063239773929737949665845574031494593243544270456362653587889055144516884286508385822270134938158788871356670842011720735385008405396439539307469099939476301134931225494160872179082344022890283499377897361412009524319958911981539720991529722252984465273302581614049599563563415001359460479355603774500358742565106314217457052275499818983473315060176933817293789198627654739261962890937774369957144478726506275135032593419127878108449671469149181697184229137034512272065425596219116191477726318748393395219377956760399972045303812480984381522966827708816308336696012552727747542228681458535553008145120193025244481167992048513769960812826937474679412930573563301742578644219923565988473917662003660069207000777800087053988905076938226811876557364554610424389789178551329168648722308361812288636883972918213695447196438624804034710832295616172136407069776130372841585985457788154358355090832766016635364901722987998018564461276461736485119867089853404372491419866039985597627083908396826002542976754447353403549158984859521854813752840446281927752858032297941834642869058640288257369406650539205739407027457796803168184729356583955372538001161506668985229778523043553173188852631103557192856338389637901027730308363303518048027601510329568447323579982455485478774997708301176744564008824859513324104233538438889489199731215528088112822658526323029363803462123295729700998209258121037552385537806416836243470874448299859834669663988297274632530244211653963740708616378783912534918293461922883316929141369268659793885779430945893503359964794476356508943470953613651966757100380192546590520014757102618406115642573744498645875517983355229808610927799722993366001722581980414357462143684339398447437783453818620212640927176528503271124496347034238604010923134025385092939070157679874095133099646988508465719186038172482478604989522839432256608028851982879195872224343554330911409698725234169283586030231218099350238082212520881968165610863039010219765785307939025644772259591782851361773874405921722770998542080099631822617503144456823042022715828622832992154732415506827913974278643481379308377038351436393156527463185340740110669244223789315981450113979121677559036416486145131453273192642455643635247759906492856078601791721475918652219428731013780077601708241520576239305654765553113895389141606145704649600459065759247204883512620027716308636230281665057936634642072362601446718282317642356058404517189213268141149705051698615697642399455735954797183251084812773522672910492551134708604568601012)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [571203542558136666567694525799073528119842154116991304962636552785102742299151998755654862702905124827137,69726994941178792609183630680191872025987696247484040304287229831147470666170838770119837339630022659,571203542558136669054432302533036441361037434363251556598933265098535566428310712383373175659482803449861,571203542558136671043725248149566484102891024412588309143033523011369404407312393676548053488097957097478,4697656369090224592449507595590436451119205761968777030811379578289452138763303408142672118722475040799043591,4697656369090224592446523656171971398886352843083198188304437380640349109616876505624949956127491983822401544,571203542558136669054432302510419915481362031825304948741208919821978534645456486103910065437964454965257,4697656369090224592447518302644797306538381540665207145471468776574850646906818666225649700624915746386980877,4697656369090224592446523656171977731266273468479896105770776841384668052458660624281313161740399840545845264,1708137167256135405033298050309318406206922328562274565923650767174333677148672303420793164337710862113308396964986408570983924477979,4679299420635788317189412674999996993322800719507953783435163016635905001126196096790567147140158720158314524,571203542558079628563160726928710570473996089970058522291975745592496090277925129531906921828325162856566,8511596062154764362636101899974029837539611674036932366979950408014786198110428417489191921889401,36997413005813306931700097079226490,4679294939232860087209192534420420695480625109097322639309022724886992790268238341839678074944267717766656203,4697656369090224592450004918826839905381440518820225934185140573695930543638959753463202072606579717451133140,8511596062154764362620722931838374134387856855722184614920966270523150122341866917019394722869486,308697191981920972854659851213393552852370863902798375832707821682874332396420260033902527501386989753159287674690485137751257327,69726994941171829658588956829865777909708663200963246246295946441117558939707625516108944470138007792,1388517565477444888749134906536674571464945,8032477999572977350579135126286592,21073691127132418417237295699986339987151400427293793532403221383116199323180938477506599029912857541922648744334693257818379,8511596062155614295120453721248193435759599252680149982193185550137333961575700108210811833528803,8511596062154764362620722158681013740211691490927574686676530548359115665733744081000648027517436,42147402128848300219225514918875064846293789431804396206889610918694359737375926516406025792217661160047072375026160205148671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 57447773460527934269335604819825976458386541521632495631861820628460385947068189728820323531195068499911654965213971324415439552320906454928815689924034020861749911229784956301492009844629549617907050732581752962123778444685034627036022293678378832656538947296926717407048819517983315327309107933297982404958162683247770140899430233635926445609766508084023813779581247749897454227069380573513341805535946151248608816846077187493566806781970485538032888754622526930664268622197398934020319801795409394617664777081041614616506731279387080803817298654951723934204594955260297281813488598949708729598439482710309512295244175202945968787776219326689562045832386077532770355904414269439520066922961596388413751621303817138266501190037191402087667563986063880783372027974817722156851325740715259378087128352867046358419706174055842695689169338614673771762306046355061886899424791904924568549605803949180677102671962980172003276078350098109619395773476241576096243025832924608477935877109272720411060266878222023825044044677895413708660064903052605218418913124867479518664167886931785325798949338076834995640517759192879712168633356630652972775306612159445400610039146939094262510042831860040278014703343542669118744770219897226815982221505122187873297518843092923986430270284493404686370532167474903236678708707392128260408253554078405267353448459941466605923889823723084349677939335528619891217092212114494475954906826035278464717849398439326276422759330995093746466709757461275599229257027561606544551617489027269986099936223811157185023057590333290379175471533024054274456745203309381870017405184094208610351687669855321731923162183901691141710845905776176725274095540244573715843079631266935123191546127958331913925789461353215466883834835140288942959717344077741939425286445621001853281717966134287255077611395570540003454681299464190760373638208557526692073775227316222205195787972744480190892297857524645712617610044351120934821930888802055474258530048344558115151752427825164654403048845856656660677555888463325252594561815791941452735620884360609846782746127702002818949918252314310688521196338993245444288104590874971276377172204552162597706666599361116308133581515377267775044679024156640655202057780582696865814504650174496359559912440721071696438213314164217079444429148956095474095506947768876033697337167990396346605284367986584372630171862624429922027940021552952390200817777738789063312643685789985545503911692756931711389309513171224349775197165900547722676195575822667714633921468129533086658170251876013004733135307120395306685202477530459060893976234879497810181747291869685977051905831257594485609749575003677720152925048145156416025661900706659046136370317233463336296395727959388447828256585929451362227500675257029830382815749410425645833453573826443945628427556459778031102392112707184185598510295822158792233345326820749369503783421248103186704942599551855998891496071681508693486537122831732004820144839924984603028581297163554740944991665007549219622610911826999012695775274838)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1039013191181001509108974872885865935084393090083832729905202855512983607612243503089788760587,1039013191181105260634821010894554862763622955649432370873191595475748773573318948105062822799,69726994941171829658588955923914864559814176693678691833254138252157875731761237797218168022367319033,6369132329543478933077615370300457350808155072250580109377903510244812035783107821955614857877776462524607946418487746949705940146903581992568337407]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 540940899728606266195294488806892489823385444463029091328369119837190186862938706401123681889173541966989636609286475656734653408512287897762684414450611707254676890828179759205692924073609193065075819176313232302148415135271162042543013849143056323980693700438378478133423956142216887691595447932039525700853511527680352884967671581658038863428459418419319056086329969689796050748428319129916187585245985888736054286684831691384214703788724046349482839392333044454953545210160314617305076379184153221197118200401454829121119674456010319515923090025229808066536474059671009467236542187742210732237856065523947171396118302793834054207887540916594091975341206947431516472973739487120110830674510354757495801663833897595897272628013155339275634792260853329618544618336569569582527378893651906438699823254222497646301870575122496557144792843243601695165108814395571313548842287151746525846307006602953115522303037964721798463609218741368177112406304676109693702724159403648498911316373666177452315929795230233402118604830426095937762967078888464048958483259457287664539985622655835963495773483950716945666428358404982009730611743538532676314638692742580508191499428953406018497151375526684951123821675000458685699033015362308966884669811261604365616055020027860891991613470537535825206499162813834951533282161731106526949944927687025736516225919121015657513135729137262286315457572914405094391018199235790289605729886867651271573746761300190154109536158662933565461513966650859978070500425596380539198846984176389574670539864402064725464437952000579292984920957891802652824281317111479463592195700406241836943544497384357569175147503168318495691472701139266286827362147222173735554752527382144969612474344838412239793202589228601316529394765924599799776442977882730191327380243564927401363408637203321307913047868693382626001967705017993210784243730974703673776974897116203052991992898114505136534935711142851954225914061988794749544842507879379657883426837374009953119372157212689419875986702630190873850109535257337138885327275090265738672245916855341913598699195137766400083823910417141723694037782811109889468220755634192266432843423612779304358126329919331291562191741244766236846326831299991756379742590759943448068980108360863437641256815808103304661322087238968341630933749295272373720032336631625762358502462288590181490563881101195030550476348517457158458990662679497701355131697868735322639012314543192409658627430359527895775030251778418347531442063944900003321862180078242804894791221281615340623947613690409421870839151836862939244499013850207598057128249590288976055767383177597920095283306977509901603393846537164907954087248073766716138413180917843566453946305494709968006605396089166022735510426912083239615421577516565946520198286514532488334759809966869229684320621822577090458106177291683704)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126832664939087098279904159287825431528856578379374112537256207948361223698847432733471761]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 18 s18 13312 (Replay.Compact.unpack 18 13312 1737490742367386352665537873669448872344248123274857027468106704783229073710999076393654166751040)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267037403992838700517349213414247504068071547158282776084488 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13329
  rw [show get s19 13329 = 62419173374090228267037403992838700517349213414247504068071547158282776084488 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267037403992838700517349213414247504068071547158282776084488)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267037403992838700517349213414247504068071547158282776084488 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267037403992838700517349213414247504068071547158282776084488 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
