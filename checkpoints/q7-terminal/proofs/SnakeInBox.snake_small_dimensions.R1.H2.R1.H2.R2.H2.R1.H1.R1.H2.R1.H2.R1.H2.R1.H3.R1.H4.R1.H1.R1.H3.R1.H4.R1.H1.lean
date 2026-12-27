import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 40133852209159)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134926082057)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4342029)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356526526474) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (leaf 65426780774423) (leaf 13745439023113)) (.fork (leaf 18143619751945) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 51129237069837)))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (leaf 4210975) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 54428308889603) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 723006552590849304252500951044) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4309285)) (.fork (leaf 4358437) (.fork (leaf 30239724199943) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 62125695688749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)))) (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 4358451) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (leaf 34638441930775)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 52232641437767) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 44535120437257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4391247)))) (.fork (.fork (leaf 62127843434569) (leaf 114906549067849)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))) (.fork (.fork (leaf 64327135043605) (leaf 117103693176853)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 68727329235029)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 52233044189211) (leaf 51133398278171)))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718556701)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 61029942616163) (leaf 61029808365639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454227529) (.fork (leaf 62129453998121) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 62129856929871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4309359))) (.fork (leaf 70926084202601) (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415253)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 65427854778423)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70926889525313)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 4571543) (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 87421577519247)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4555175)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4522419) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084509830362490931464203714710)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4522423) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 105015642808479) (leaf 140200551833775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1104300550529394713165380698174)) (.fork (leaf 141304358510783) (.fork (leaf 4555199) (leaf 106115691389089)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4587973) (.fork (leaf 127008023109831) (leaf 1124119076801860423673539772486))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 114912858316945)))) (.fork (.fork (leaf 123709085573265) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 119311307415701)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671189)) (.fork (leaf 134705007206549) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930377) (leaf 141303956119769)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 121510733455565) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 123710025195735) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123710025212065)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345490593)) (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129208120270947)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4588009)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 130307900154029) (.fork (leaf 130307497500845) (leaf 140203773485263)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4588021)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 141303956283625) (.fork (leaf 136905641238745) (leaf 136905641107641)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 4588031))))) (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969569)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141303956119745)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 10201751576)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 10200834072))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) :=
  ⟨⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 105565330604086)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 136351656640566)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 136353804124246)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2744331)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4137099) (leaf 4186123)) (.fork (leaf 17650810896) (.fork (leaf 18858770448) (leaf 20335165456)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 26 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 62 1 (by decide))⟩,⟨(endpointC h 7 0 2 0 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22885302288) (leaf 23019520016)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 31072583696) (leaf 32280543248)))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 21 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2744467) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (leaf 4137107) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019585560) (leaf 24764416024)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 32280608792))))) :=
  ⟨⟨⟨(endpointC h 11 0 42 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2302115) (.fork (leaf 2465827) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (leaf 2695331) (.fork (leaf 2809891) (leaf 3022883))))) :=
  ⟨⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 1 11 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 42 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 3793059) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 4186147) (leaf 18859016238)))) (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25569902638)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 0 62 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23019814964) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18859081782) (leaf 20738129974)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 62 1 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17651204160) (.fork (leaf 18859163712) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22483042368) (leaf 22885695552)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩,⟨(endpointC h 31 0 2 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34294202432)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 42 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3596483))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4186179)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 26912325708) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33891647564) (leaf 34294300748))))) (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 24764858446)))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33891663950)))) (.fork (.fork (leaf 17651368020) (leaf 18859327572)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23020077140))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 34294366292)))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 22885875798) (.fork (leaf 24764923990) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 2 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 41 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 17651662968) (.fork (leaf 18859622520) (leaf 20336017528)))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22886154360) (leaf 23020372088))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 2 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 41 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24765202552) (leaf 25570508920)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672))) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134926082057)) (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 663578176264681548157429039108) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4342029)) (.fork (leaf 43433863536647) (.fork (leaf 668530540958600925356526526474) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 31339638366229) (leaf 48933971894293)))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (leaf 65426780774423) (leaf 13745439023113)) (.fork (leaf 18143619751945) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 51129237069837)))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (leaf 4210975) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 54428308889603) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 723006552590849304252500951044) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4309285)) (.fork (leaf 4358437) (.fork (leaf 30239724199943) (leaf 34638307647527))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95115071037483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)))) (.fork (.fork (leaf 31339772813363) (leaf 4276531)) (.fork (leaf 4358451) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 4243765) (leaf 34638441930775)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 35737953558553)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 68723839311917)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4358463)))) (.fork (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)))) (.fork (.fork (leaf 52232641437767) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4391247)))) (.fork (.fork (leaf 62127843434569) (leaf 114906549067849)) (.fork (leaf 50033618231379) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4391251)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))) (.fork (.fork (leaf 64327135043605) (leaf 117103693176853)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 68727329235029)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 52233044189211) (leaf 51133398278171)))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718556701)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4391269) (.fork (leaf 61029942616163) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243913)) (.fork (leaf 62129454227529) (.fork (leaf 62129453998121) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 62129856929871))))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4309359))) (.fork (leaf 70926084202601) (.fork (leaf 70926084153393) (leaf 911196409186092209084383756336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 68727329415253)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 65427854778423)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 4235779) (leaf 70926889525313)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153)))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))))) (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 4571543) (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4424093) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4555175)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4555181) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 4522419) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4473269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084509830362490931464203714710)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4522423) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 103916399665325)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 140200686117051)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 105015642808479) (leaf 140200551833775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1104300550529394713165380698174)) (.fork (leaf 141304358510783) (.fork (leaf 4555199) (leaf 106115691389089)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4587973) (.fork (leaf 127008023109831) (leaf 1124119076801860423673539772486))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 114912858316945)))) (.fork (.fork (leaf 123709085573265) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 134705007206611) (leaf 119311307415701)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671189)) (.fork (leaf 134705007206549) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 136904298930389) (.fork (leaf 136904298930377) (leaf 141303956119769)))) (.fork (.fork (leaf 122610379350171) (leaf 121510733439131)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 121510733455565) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 123710025195735) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123710025212065)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 141302345490593)) (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129208120270947)))))) (.fork (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 136904835670185)))) (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4588009)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 130307900154029) (.fork (leaf 130307497500845) (leaf 140203773485263)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210652010589123188785268) (leaf 4424181))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4588021)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905775325369)) (.fork (leaf 141303956283625) (.fork (leaf 136905641238745) (leaf 136905641107641)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (leaf 4432411) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 4588031))))) (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969569)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141303956119745)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671)))))) (.fork (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13691412556)))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 136351522422836) (leaf 105565330604086))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 136351656640566)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 136352327729216) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 136353804124246)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2744331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121163) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3596427) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4137099) (leaf 4186123)) (.fork (leaf 17650810896) (.fork (leaf 18858770448) (leaf 20335165456)))))) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 22885302288) (leaf 23019520016)))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 28522446864) (.fork (leaf 28790882320) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30938365968) (.fork (leaf 31072583696) (leaf 32280543248)))) (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2744467) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3678355) (leaf 3776659)) (.fork (leaf 3842195) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (leaf 4137107) (leaf 20335231000)) (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648)))))) (.fork (.fork (.fork (.fork (leaf 23019585560) (leaf 24764416024)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 32280608792))))) (.fork (.fork (.fork (leaf 34293874712) (leaf 2301987)) (.fork (leaf 2302115) (.fork (leaf 2465827) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (leaf 2695331) (.fork (leaf 2809891) (leaf 3022883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3596451) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (leaf 3793059) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 4186147) (leaf 18859016238)))) (.fork (.fork (leaf 20872282158) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25569902638)))))) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23019814964) (leaf 24764645428))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 34294104116) (.fork (leaf 18859081782) (leaf 20738129974))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582))))) (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17651204160) (.fork (leaf 18859163712) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22483042368) (leaf 22885695552)))))) (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 24764743744) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 31072976960) (leaf 31609847872)) (.fork (leaf 32280936512) (.fork (leaf 33891549248) (leaf 34294202432)))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3596483))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4186179)))))) (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 26912325708) (leaf 28522938444)))) (.fork (.fork (leaf 28925591628) (leaf 30133551180)) (.fork (leaf 32281034828) (.fork (leaf 33891647564) (leaf 34294300748))))) (.fork (.fork (.fork (leaf 18859278414) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 24764858446)))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 29328261198))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33891663950)))) (.fork (.fork (leaf 17651368020) (leaf 18859327572)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23020077140))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 34294366292)))) (.fork (.fork (leaf 20738392150) (leaf 21543698518)) (.fork (leaf 22885875798) (.fork (leaf 24764923990) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 17651662968) (.fork (leaf 18859622520) (leaf 20336017528)))) (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22080847992) (.fork (leaf 22886154360) (leaf 23020372088))))) (.fork (.fork (.fork (leaf 24765202552) (leaf 25570508920)) (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 29328605304) (.fork (leaf 29462823032) (leaf 30133911672))) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 34294661240))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856974738307892275596510602104837,1862084285640941804983915515913,2436488464164506157716462047249,20690524044323148489539790337413148,186104251986542214890497126556064026666,297767842154853557047076814216054706278,186104251986539797038821883895200616565,43974660955555465882030788471492726,204715715923834479875035254791665913977,22717804197570936019325552790081729,2795589178279578608743152335584827031729545696354209435845,43567507215594198805125342282715335,319035490642062546810317962949732339913,42512821916204311943080085215842506,2466242550864079988654623822032,16227383606804815303860664960028881,65041907921175605201674990179909239969990794612951,4536095224758256227553485590744,32886730854116157514563312765433374896712696565980,4496476306026850073976747790561,29856974738307891843248747082846437,311059879278437808195661973974506148071,22717804196366732980586534314741996,334986226591506927531424742891830644983,30402882598573660672295,3437763477358726616484681138017864565331814045278221331213763798896978,204715716399240931661029344854877540692,43567269502090665129625028923593046,1377628525435628610650907862255917913444695,22717804196366732980586532435136857,3169205089899514502266808701274,281811994949073091083036218040371122523,139864740188,145237709149,110339658079,281815159004971260743622292214492959073,3644650234838908665822849798498,24989711405599679413259709092335972,147387617637,42269670743487100654289191162679656,29856974738307892383682901658997097,2308629782568823610469485178274284269998442,2951377208353343733151826252139,149531234668,129667010925,139865002350,129667797360,281811264772426257750606996552715342194,223676219365146526047015286,3644632100508856551023087980919,285803329829589708031888176537700602233,42918648374063510722972253082227067,1677031148742581720629928332301936687190397,2991094064391856910206391095679,232140323415797669238149505,28337441763843861025155,212692057929625910616795628322530791813,40648345780556591932503439260586380,19959772940111325255201796774367633,163509973147561488850522944444506804633,3169281252668872079474821173658,76005935831181260494370959355347610832476928741796,25532942224677593944486,230704401396627812216899789592949746620771305768049476914200827346045001798056,165507141793112999298809487906740375980,212692056859963508390201584337504178605,763345602121020971492361077980305333618138124859216309,165506492359890258497954821390147686845,1889952173000807063339742653753974984203415035104444314953057231950609711704314328,8511587902074494022260690172945547225217106060974951325805016763446581134082700355857339864584703]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 961791890784611742010100765657416978501453120839105309052988736305760958648430398166032884179594133662515681103625640189348599111850594817221908764506555341145536029991812321234515702110950914699536677114417175728552643856671356332193380895305654314152470628828657093115020396729859054166613768771437053945764709406677236857406349895271467061537406589665729823578638794057095251570041680653341954638483618549133526998122751538505538327870463918133909298397705200159030951509676958523932475992847117830163795916205453024434581584136011631075371543824739057663423332919257369447500043943303832811103831493612101265983224803937096409160972150537205193620207493070760711541391392460310313211803381486750852704908381587209411099567461697322205699279918117197049656205171838398627766743107272765317166676614642635706809801966230727734348740627120116439725818740619931382314588989773521884234371696100045675250372207899110507874258367380483543891694820345655890581171814950033257859481949307908472360162053958831839989978821502677628383298807823211727404889612234720777299957277740164356335203443812243136052640577987277460330143041522108938906836951114812588647412816241366459896392805917214905716451890893739724783044726708892278699165657316312039886841305078523600231816164463397015465292502455834196153176432237435537945710792427569511216511610117847144828121599365713344939345523181323601750497358307989933844700332428025679912160008057103669199494247656067725841825705705213308702856644201417248830114912206904884543877844312866047588935411553058712980765048977731343686374657934637258782447833759721933741256211745422361551932730745301984737423650896595688319160235739477982873987194300935721741295404810886453933504629851914061255954870672931007481849256635043722506396986034489385422732412000938665428025483280261658103293581057033767241024858627127325056001068379852090346338082066725941022702787723205311334929123342634317799063086706854067888949943616015400370507477371820563326016752785617609097873104814754844842581791285574832864658218788299760470847692019821182590232670901133584145054489094564740270406889100441252157748244917846462265871693827057612899290087670193883828819018590905998947600093573316889075307689847738851044090566614044282325902788075645366596559355672270316287298210117607670838648199449884989957678759442454493999271943854686853320626350614043033349165127660787146156486248961972866090443208942636451956733782219612722846119079103630726658783103916167098385105740354443382683414690906710178872300321298204380998137471761021363680341528336588666440969710931215199061364743862620403393972920726663462079025910315413327387101996266243842251416131001048641457891320099945929175010232203771750270576899769835228388531209611162564246274678600642529791659054880625780404203162697438589415675180511283178107025703679501158695929727929861282957101414704111035463624418538632175426586990365932575496200661399534779116987588803933704138931820380322544580174418946333666943313989892060859940021993232111342593832263695527288569361109750659415280410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3624840776063483376198047175171,265862232723678548598829126245079847518,186099059659935641976475227023529480811,3169205088866370713557492830844,34401264525765547754731697400451829,265862476172014914599720371987679810295,43162096766047774152942870219264760,24989711368122979023220606944547578,186104251986539797038821883895201075963,2308641084901010426155525582032168899842835,43242750948432238402841872903017238,289791500574969112473387018223030506323,285803329997958015855437189731939980117,4199373111202938668743448073046,200934070012576412912568439092272651255212730873040410682988528741109080918970549897007959,201928716485395986417640720288301513269455730007533933837931976105021878000943972523447128,1768274060123221133309754319559570881494606475894410597080579954657837482885955221706154447706,203918009431035133428149261713049200851787590923447740940101942324153879709986699820405595,1898644362608628242834468969159134891016049202664079720718535878879240662389811817000397706078,37889938074459964754846613085688673,265862476172014914599720371986606068579,285803329829594543882776625237187826532,38332820838172078710612571573663480104279525228779671482822343787453402835421092486462945174707627048349033042790,1644360053834124907879560590187592115753832,265862395022569459364472591800288678761,22717804197572706780649241734026090,571203542324484567502328329885949227640501255501765605665229826440640045291698839010323996545352924140396,285803329829589708179498160130666992493,148459852654,37321971159045143031472553543996272,69726994843389625003467678441592118234301071633813162918186014702747990994451154907626211900601668466,2504627776457083889428273678758212391048054,40891863459700451058728490971698040,334986145461866095073265998020944335737,27586176758401615272575240493470587,149533594492,36348603640774365979220955191317374,41657524977320113908159717963498964063937754141571,32453915510860388548481635418870661,285803329997958016003047179914728379270,42594189297145527381072347183256456,34401314102605517420796239815283595,35374632025900666463176820036080525,24528084718332081654354745201941906235385394495137608295403891111156421784810688091022,334986145461851585601670849906387719055,212692057454238801643915383324452230033,230705174864024304265747215369804212589967913189641587490648502926073271948196,277024525183273767174544608786294517167627478106740398504734024754352994536425967611024293,44542568424457712653901311507501991,41945152189828673927506035142103978,24649501524096189316888011563907819104353116274621203879756369916233393769254341841835,30830530399281991810323858977592238,3268289863133308068728265839535,4199313873395037688543783949234,200727545010068633427437175704557556661,273045939291995474037301550801119950446823828900361616765210312939207718560325700606759863,1393946127743897531169916802525623562802107,319035490701483668991254199913860305853,305741587804222453912633502745214981055,8511596050217367332167475542542968219309276669099311549042754073818374324282997034260969007092674,3941850149484205748954369037251,4476666848432088471460024292292,24502874109260193320881697697502150,24502874146735860711267074377716679,571203541923950313713154178588626232569486548121631134971533024812879618644188557418304776392061548499915,297767842768886324675532517439380132813,267575383691487823624038189475842268384645978225508248772481331366478295327590971888636878,2236792334680026923313574304162774634060401759900959790596232436498759073935128949784436020176,69726994855615323216984486768404696577102502633918768673915419270447196415469751463815443297967018964,63734730825566726285684529786689497741515835043088690582597559777660466615283612523261770831561458213239478817751,265862475865002157194043504385235358681,571203541756998919164246693292867541477276109425893608633292751117229778584939322994294664019823372473309,289791419692923541869961864077247124447,271056646346356330119125865212870014265349171281089682794564579204730411806678705517368289,281815158995077412869076046160164295650,32453915510862602248077768600622051,4199373112531194322840518398950,42350324925871564904188193846432743,42674843479529991630971349867009000,41701287818554711450621881805280233,41864280006663542030578308029223914,42513317113980395484144620070376427,43000094944468035574319354101240812,42026539283492755393969886039512045,41701525532058245126122195164402670,42837340469862738669863241236419567,42999599746691952033254819246707696,41864517720168846701602688316085233,42675814104314913518560578367525874,43162591934802553608735312398390259,42026776996998060064994266326373364,5189572799381311270169442849781,5090537596238480848177512911862,5288608002524141692161372787703,43486615319706200879726026239841272,269564676637126967542213875064092204566120635844780182743127065100955602081237966978028537,267575383691487820973592346071504921205718811241590791873365209193382964093187833475896314,277521848419683553816699991034441338007727934257537746222174488731246154033438500986557435,273543262528405260679456933049266771286924285051158964482650776916100878057338233982292988,272548616055585690045592011957310476785650539733481725946885971135409890297716305643967485,274537909001224836614213540949897760146052364336671116816647827042982528285766439146099710,277521848419683556467145834438778685186655101241455203121290610904341485267841639399298047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20224613666821461484141369195421003618058001328357362768359214379551475758075955383580747725973596265810515235141616876992458130632411409044467080489259967386942047141914142430330367666415552215160169618432230406595147218403741631995303124637841448022522062118333544131604537548954712531433339792679230988715440605158388716196900278517762195798651087258739734965858029721142938987511912763672841922688411666331301209324966946142443549001938327564167215004576925581237746949059339953912538863169673993565309208519353602643616041797227110685391852244006997307403092575860263776774214041210786796626190607326132264525508436535244067842477923201187634820157656870978668546871253449974360606563313957521330471933619719047457157870891891143185943343254142904384009812609395509271082577974698216801266588671409104148609052239596506710839620316492067688274080874311024364243978854650297973120726982038911387151036952124269885492745060421406348753539214140741838557616869300918726869120875906751946799430353188144419545213077598511336120789501852590064672748213111744179975621862307179981126634118279888577645649502447695038381182949938897309311170542415409607096114043034810752381147170371373479870376245804057126047728306463785599686303481726992279730923349617610117920640459054181440265629199842347973013580659907442442905248353923226674224555699950394629685224557083617262992849686871615671560067401656792922939573666758071276422293235617046935330147668860097676180548643578135326832403757461941712353086932431243810968512790866082730203090365812137513720939091614137330030127384463456081784298369969606573673726378580336953960438987121273859488263454407442980591907898824547937844110220928133154621706401966728103063463973885322245257833210237316870117873093835080156040036200488110852925778015893222273365258471116581867148722816980463636080006712468994275254006217831944887703582243241968379351874511617226087550244902610301425307842756515166719343204309054090082187140115868489188896639977884284960618143225440713861814956681983517463488474534554292973241123204201211041200540709305290613808420839110976339848619895591752093790523752412592947757321216858142433587791723384676894625088361093599514383800602313109155077261894389687592299688277961357039085223420644295371074504427890244644447403616406849910066457880309327569115220845083266001871479764587659409681351330011796101867181726918353617412699538072046944123470374143351776536157493185195053286272774036167259242689082306410505218689349814449634052576435749786210269045826554712773613776695847904207035614483051975848483653868244450301476985259701443125094175045833791371624589260194277681231826029358119198570038603667795755457773438077596242063763256854576415729301251146020456480254827954902218269301984832015318730750966796923640108598833916360469264087589748767894443821544593948712671169478955403704424391704302282831948938669264312009036163905921392964326003768482912441663740291424204653670721580003364647685764030169065548724105024267275670737668975662817112670734086220683650676463568604308201794946664993877288030292686333657930101470996003598770666177995597496589701142262069440173690334855650999304856161424659581786107579532159822666783329100300567585343459406842621387866606352406159946982930619065967048511582689420718377205)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44461359499843887198057040104985601,45434994447018386152554990564086787,138791064580,138792375301,138790016006,138792113160,138793161737,41944676733798531495709248820712458,41944914447302065171209562179834891,5120248157181329974775091893260,139867362317,42269928198736575439057253054944270,42270165912241880110081633341805583,145238496272,145237447697,145239020562,145240331283,145236923412,145237971989,145238627350,145238758423,145238889496,145239807001,269067353400717180900058492815945383726020179693982835025686601124062442584225433602495514,269067353400717183550504336220282730904947346677900291924802723297157773818628572015236123,146312434716,271056646346356327468680021808532667086422004297172225895448457031635080572275567104627741,44218049870799285927118155486925854,140937696288,140937827361,140939400226,42593713841115384949275560861864995,142014387236,142014452773,42918232394773811676058716882441254,42919203019558733563647945382958119,143085311016,143086883881,143086752811,143086949420,143087277101,143087539246,43242988661935772078342186262139951,43243483859711855619406721116673072,144159773745,144159052850,144160363571,147384931381,147385390134,147386504247,147384996920,147384341562,147385455675,147386373180,148457952317,148458738750,148458935359,148459983936,148457886785,275035232237634620605923079793707233807225653503551007634972168846780356548375834108892226,149531694147,149534315588,277024525183273769824990452190631864346554645090657855403850146927448325770829106023765061,150607008838,150605435975,150606222408,150605370442,150605632587,279013818128912913743166137778881800528029302709929789374495880661925632524476101113156684,279013818128912916393611981183219147706956469693847246273612002835020963758879239525897293,42188739131948003989034980151104590,42594387324021037397513925176824911,43243424431337890851080237217977424,95715287761353864572294872056528606289,140909039756728976638505898854232331346,164835144037384193664963945110226310227,127616759660223279954587549687678735444,41945587930209488362755018442871893,8762595218031459531729811590747223,42269611266746657269405941041075288,43487744333112172858460556668048473,151547569558994949788781544544769545306,43811946032154885476094455557788763,44542112777886345611356556604085340,45515668438861625791706024665814109,43812183745658419133560577319638110,45110416416619516040888584421905503,156864157617870763629943417648714355808,45435014256477161523720047385777249,34401264526974030852492955592594530,25963197756440607443559670334100579,24528084718332081654366264537630938873927335311650440757200748137342417104366522078308,24649501524096189748247158238318055819025357666935294657950680676882553466912105829477,1768274060123221135123312484494520458102136855302016570642441162108855120737466838482940335206,37159692081219635016118158491751527,1898644362608628244644493439964529908406123176478939064687449509871703921969227581446060250216,32291636424574613711617968346076265,3169281252668908119266956416106,3169281252668872081673844429931,4437086614293784211702045217901,4437010451524426632295009490030,4437086614293820249297304687727,4417202202117578852661522797680,3763492480381300689683561190513,3644650234838872628229737813106,2674044787859293621126533813363,216680227991626147812073671582868935796,3941811461496542637806823085173,3307908780684068547398021354614,3307889435804919377075756274807,3307908778618033211142551573624,3307908780684086572792720856185,2852329916837526664636671726714,2733473164185317259833700914299,4952064842608042356492755145852,3248480404358026903089242707069,3248480404358026903088705836158,3347527697054273456135469601919,3446541139975180761164048897152,5051104882929962842485103203457,4575714142308998702820923479170,215350837716757361802056450171237143683,4575714142308998702820921644164,4575714142308998702819847902341,4575714142308980677426222142598,4199315081582879438439014732935,4199373110022220940639400629384,4199373111202938668743985861769,4892629212726920901417802077322,4833217762395335503453115126923,4437086614293820240499064181901,4437086614293820249297305212046,4437086614293820249295157204111,3169281252668908119269104424080,3644650234838908665829292250257,3307908780684086572791647114386,3149471793893482829642153792659,3248480404358026903089244673172,3248461060364195340917863093397,3248480403177309174984658392214,3248480404357900795702069695639,4496476307207441694694159094936,34400878289681773813847194585011353,281816538684205374286563181400411247770,34400789156790314666822143133881499,4437085405367964597072870511772,305740695368295163999969028906449015965,25962722369331634563314672255538334,4199373111055364716153771660447,34401264525766285732600836907078816,40891863459700451058748290502497441,69726994855616318652755474847134076564959775740882027145438241211769888636769530893192337861103850658,36348613619248818930118715507741859,170159439421858864229829320247505327268,40891863459698679883016460899718309,69726994843383657124541832677351994809237806326403026936027898272661962070010942405516852558054233254,265862475865004575045682733644121642152,26611551472501989533895802172478633,35374939035030261663501614721930411,265862476172014914599450145013847561389,34401264525766285750615235419706542,69726994863764960002842968330799021180127308820639044758472457908557433078398292329361042473604355250,372202987712335879953086845153663128755,285803330275256584802972368094839116980,252563705030931376126233574522846287031,1211817838318201631243715713523550632703165694856564180834524260447976601258634243727499180655753747240123,265862395022569459069324686621476656317,305740289611161948329642283204863235263,4679299416534793344857675347018849000049204631906881697359515942399669720890822124323307514972979016768165058,33270094733347861947766779545441169638988691705218458243303460525900610120299909223620,30830530399283615249872336041448646,265863855375867962913309200399693518023,305740289611161949215212099532488086729,319035490404367179230296328083927471306,163707363415856724000925370810305104239307542402253,38944762012251852807179409755641038,319035490404372015524014729752478749903,25962752094399687247816819930993872,2341268975356205881830385713793776831861969,32453915510860388548481635418674386,37240900967143111301280301044536531,25962752094399687139712835882325212,41378651200962698327495734434960605,41378641290187205579067107781088479,1341079759528382104999911124498852189135359725388960995,36348603708474949747403141386605803,3763604910925408855148904453356,41378641290188386404907991969535214,41378641290188386404914592797889777,1287211731689061390534399006215223190654449637381281022,41378641290187205579067105898108168,93181836446898737465609506441047436784487570871565,69726994851541250475061799395304224391246068302740159352342926579991428560875537662226649367708177687,69726994863763466029437765940994413155454900893753800655704714942978469072776923512976657274420860186,1269244031050201003307532881114392511212653810993861928,319035490701512684686700505707836347690,36348613619248819020208302120736043,41378651200962698327502338215843117,334986226650931676194744017943636219183,319035490701512684686790593093546546481,279013818128912913743166137778881800528031860516228302632201397319745702169541932499866931,5620408538847735341439116704470729969573631285,2945653665003042088581688901435088437089590,163707095801495743952019379278539381762534942348600,36348613619248819020190709665764665,204715715834672574343773432228915320122,256314707251152129486492987,33027261121819646366587337711494481103920737160347646343349121693881578196859567478079,32453885830526723783090145503745350,265862395022569459364706811967602955591,34401432944849288871359028661458278,34238985495089327422093531833013647,37159860451945310204367207345001918,69726994855616318652755474847134076564959775740882029703244539725027594153427350962837403692490560960,275035232237634620605923079793707233807228211309849520892677685504600426193441665495602642,274537909001224836945753506481545736943979528624611828739466828185224785252163910145414643,281815159470450015765102546134716814836,34401264526974473646414915732411895,369546073282943220349425811689477051897,571203541823825910959784203811193099421772628607610183016862179641359539934303068224123504564459704260091,89998928125605819747535424397108014549023544652134864063567357,6039725827727055875045869130949795108766249462911144332931461183706623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 204292522403013580406910255557767888708122105152602065343256729210726032873147074348223166248168007167910022316710623235129957918113951073047266197828785906218514476783319524626226995617041134904044863908834348550540417546450705575444064981668315917962137000386421657385637029448560597273023710300474442440239590052382018738283850550997864733003905453320391942705311305455877949652337561739812130509859275260701791612602680330099430532154316995952001993203014536079335675857033810965837008391503234869680215691003350334982170928809044119777400258383479046326946562841618332558138997908226298473054742593497959679927548627666945751203430213132546050976410408822290773373859247257372654441834426063849857108578650234091931097700763367497284308784001311720428803269344101284059574928540289528696359514483014633341992923615784758226782285991004626425630731919369240173688515429464365506011375347305435178872721898107314859327587885472379332245968965280855149869700438384357743550415887291208204357248456575355936706542534604430553182462740363525796531194455417824793989102891051580570571785275274229041325309560740832736244021835797229014901556873079351280984070575294280573524744534212856777284685287375210413867680242046287481601676570028990799883683915210930600091606429724498628443007278433998320815245241847766158432033291174966994679881540894674214338676380521740093519246944466949147450753072713399174882605325120253922842475175215589938866038490068028120621431715214806052608533263337403813880517326991371620949061204498406422058918871495571671001021211457427599955076533200714768820366862676233958044958791551675511639958035649190752703607386191608774884001421499516042211397011516254574690754479011252690010275502658587807875629988319757917640938511897275741136493168384601855822646969531640371110646006476887771243781053576604775347105649599248454658466272459079806714968647728464461943763549935161298183882940397851526574892337189775564454062741020857920609354035451490750801594705929213129264968713759158058887270945487044718015258645187070120001030336724144525982644490014639814009524569476716269104732995651041490134316197788897033938658857880327495264233055727773432290232379887218624898897251166356538562174547537349711176336889755533430324147702332871731612191688077265835607784229990829815022918902196624788779053438407637001821386827003110388637699778239779517050379904204619587290384080756341743147348821348622917734674498371330988506872873402335461414987714911752524311113080982245423964629641836179983733617107341690735981956541798801000023945152083269137948706909850943802733742149517613825413234223015373937327413943273158025677780085246525647899443192369981409539366119226176488829652893992411178089472367035369012633569809812448773435211367850263838168831731725790037255092000772662303051158453095070210811809552295347094587242504253031753521420247884624418991145241366839690928869365867962048624005902608395942700018639503729736477791297597768192764888481381178809086050384990052008948508308749367647479191247126336331961380909992577389219088223345020882291236142644592207419810763637080965673675785386641800149355182435391950927937007024144564600759143427204990826053720086064698402437331971156212100264246599237074983253609937587865947978544025511421007751883125053296579356388241657698628126888563096734793311907771114867890284463248766567863498219670018016900309665220384530696105884790073505882902233647220069614040160436580630895393841448345013986082898655923547787492072052690457214382564084742981968087719565844278144477703451252257614029578000004580703845222859824434103645152693195929442709967083401541655648955594879404946499743994994836089009680731424566605549626229310816623728182614793779009429542365157684470369646)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986145461851586930250754379193521676,32453905642403350847595833979311633,265862476172013705378482625205320029714,27748455804794756830026510030837269,751327671079381300143742187551609514912241527158019606,949721497678260896886654642025969557550779366489610763656002822651967522751129785012713624484660722013721,36348613619248819002193903611188770,29856974723799896564089489206973988,34401264547527393225536329593558565,36348613619248819020188510105638444,11240909647793338245559957897831933917141210669,4575714142308980684023291909679,2373973971095984761285114265297955621312149,168821191800840131848027118312841203506587338118808,334986226650931676047007904981048891034,36348603708474949747400941826479815,41378641290187205579067108586395338,319035490701483669729033888670671705803,319035490701483669729015869874115712716,41378641290188386170687825192130253,1039013189845401777274281273660001813095200880544789866463242172525389546272777463941445031655,36348613619257673547435674984421096,297767842154857183824535649307485181673,163707095806940261822744491173639092439244040738539,25962752021863252519134941309998829,36348613544294532688325962169226991,29856974723799896564157659196331761,297767842768954025997386648549674227444,3049099504547007381474554782094345973372664,36348613611995263976402144514283259,334986226591506926498353009581555980028,200727545010072261828227523482348885758,3248480403915305045320213468928,334986226650931673833344533357150344961,334986226591504507318584238012697941762,341258444614200919313745958197302217302307576102360836,334986226591506929154738201590283114245,334986226591503298392206174830169167622,319035490404372015081274842191508805383,3248480404358008888690196354825,88431287059663199562113333663126607758584455468810,2297739421088169939501042668207129659283211,1101591521132577405905987367026640840396003506485925644,571203541757047814494095058686442934148344927605065845405597949836336423800019892655921222254562271303438,2269384910301378700694973768524225451698038458459482452316761784445651700824015714965724337935,353583896776798888393265819896591226641,269076216857204259325090026749644489617224637506310446368041555348365264023416065913001747,138253991962742876746046859520825104149,19148843016445345784024781799429912,4679299414073735643368712082378992277832042561746662180919052362300404190617710067771307564790284599402436377,377178135908714151525500190122170624356100795231704859,41378651200962698327495732555650845,137187071774,2814898825899734948486219871193763530479391,343615741612568149783125404800753407778,289791500535351403996074101564446775076,2232718262727357972854042036471640047355765263912645175572568468899077972500274449979827296038,269408099157023010857464874322448136472502234062624552,362234832558000212017263669949102102314,25962128096455789640779783964759852,285803329829580036330057194135986018094,36347989618887069809970807240136496,29856826164950110480566163481204530,4437085413632196007489959270195,1229735796255624064928539731925942698372945668600011638895416427229463235649959479487550887649322451081015,150114232941360360520389984239784742288265542176752152036453718000952607058817052006036506889326958396,29856945013239396436858044321011517,200727545634048443732645679314963470143,3644650234838908665820970751809,42090562382721712225642074846662540811777272082869948189819489773600210369031309152601047335644052442220129785670,29856945013238510993142506262533959,2955855452973851280430014272148134914850399103835100559975686028298854211208902516022020420278376727110821655557304879483149906712397,42090562382721712225642074846662540811777272082869948189819489773965585778364034882151968544118271102313465747278,36348613544293647100473243922863952,281815159054502161532197105640876185425,539746387497260025930386816404320520631783422925687570998591854421,8511596050218095833002060190944572891154477374876981829724513290311447698513775183687050177550167,42090562382721712225642074846662540811777272082869948189819489773965585778370016408083477019050677044763535972184,29856974738307892383735682780534618,41965017434389698994899431035885241410077246356048445281603365106438444895,1377018814961397298710094143134070100016189727008233312,27098388727737259745465289083918179,3644650234838872628229469378405,252563705030939839788697532302248220518,186104251956814728986137381747525162855,42090562382721712225642074846662540811777272082869948189819489773965585778363370268154076085886671293603972749164,305741506674584039602324779197553579886,949721497678260896887383142868696720704336762160048238823026265197691535357817752794014600995051095463800,42090562382721712225642074847026813480150740965851731443277675941642616721487459134138575636538370191067197839228,231768110669998565020079765620670154834731833066276741294854676498010732554166230606944125,354245183993957794326849152608494524287,42090562382721712225642074846662540811777272082869948189819489773600210369030645187769014004308849394865148106626,372202663164052316589805480618274985860,289791906767859638938543304787067803526,4437085413632196022885269641095,25962752079892577412450068075026312,37321971167507476194809173950994314,2504641069548526305335372002714241869420428,348267877318712142683245419468543039374,3307908780684068547398826661776,334986226650931677965451300632585312148,69726994863764960002842968330799021180127308820639044758472457908557433078398292329361042473604355989,34401432944848993723449451261204374,42090562382721712225642074846662540811777272082869948189819489773600210369031309964026177245796548948699690145689,265862476172014913714006429475520649115,212686865157322237048653658938628544412,212686864563100137711684613937781184413,4199393661761154389335370635167,389921837987714112285040264515843532402372102849676058460765576276954424285091,34401432943640510751799977752795045,25802961178855216114506122074086201937788794508135344189403276812261644896928560322471,25962752021862366931282220647487401,344805887039256266552459877143859534330079412902870615571001260228329367208939202928984998322309184435292186788075435,42090562382721712225642074846662540811777272082869948189819489773600611798789735565491192844837187101925639821229,5110308364664699418077940553646,291120890849837898483404235236615853999,281815159004974888111431000675795244976,204715715834672573900997489475398571953,28315135193648142646317009315633074,41378651200962697913131583367780278,154206999769849879935613096073354287037,36348613544294975410161736666748863,26286993318060046896767398479763392,8511596050217731582585672934247069678862036905078494499026843050862055916749382617860943915784129,571203541757047817478034477152400234464106560261092982250703158446691721588180920753345242796011689613304,8511596051213531589184130245322210279768778432530980903774031618990145524990130152529435360860155,334986226591490001536878406972133349372,40891873363221060489669272447752190,281815158925738261787795402014312208383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 772472577593506644518140744966661926463696940566736259629103358002263022832310520490909341790826822152606581000932589067778361194447166784778247589749724169337134411329557954811495739484545714663341551858610248007674317842742808750497190701878522982202705301383347657682518693912651163997096419573077374701029395816889736118930925239984476629713359486216204410435381206139107630918362824509622666634578122272309209034684436291388980239573784837125193344723734382213374404685788200659663295459734410277679582156818158527347738210587614639105732340622881772300704240307851102411207042641816479007358514091092305964631474307201392669754559722296605702748100563773539255877855956801966921250172429295949742651040639139428720623755802963505693472305839636294949178141170895732562608665633722901851120192057930505929790900627805085672682718373896642123805252262250530741375424247310620535309210627004777439187007129319325644233516053349051365900290262304026691116968702187191621721987241926050852496128012517791253062412358421714327090550919441597966242483657900654221456476825324181855757535536771120822350968391600762609609985746272655739057506792348736771971580953357258599225034298406273121895507281643446724947004689941812590042530373808222140304749607463817122179511967737306594793365157722038370495897550534458123734829747970228145024468126500217360906392172497996784175389037178913826922334525106308315327641524762848831785266370653331108826165541128010299676272616092003390913695341235304268333465778195883089737012531336801660065606492834711601043938581406830706769382943325058196478561559802613893411842033641793226284434433541658114226239712472295362325717172856192876619905329479522307359926009937803554860955997841288309358098977970808691219684830939141986644986093146752411176570322894423613836094505163195013221242266683531937420803945681797397398834965796206166108311930029821798692896623208852145088925185196375882380619019996047786864160401204723772459807221257373128593974990883643963461062271933514758684156792748768273944549664832775205609733304055687584417700066282788107769905281858707086496324070305193363773617130321089191879605169687483109341324064529433688655341135030447194636360426639728734479668240157604992643000185639125026034318699284127311621483876991318031784549421302735410839377810446726988492983900479574444790387469471809893262855456418843253240533348305661927174583137476541646028899213960538599566611772784762705524774568721269927022409295146271272946668574592071038189801432537945428306515700686920942569130948008678551288377207271532114787334390882583042353985198567035883038696668898290539735647082445941635320513855185624293023590926863304243607051663691169508852213835427636193081629067389449928731227640308155613469024235119832650521337686324357103002838734021121094555161351630347003753578360749661061299357072408718701581058152618778743821984502860432382498958576630041973337735715737915251750304284866172034783711479055149904704654041340801879603053266003625448508923754333433051573884552458394087190121710234039845865452703077763187956528263910868828952888680921287767329487569404272327465095073971194913535841706356637141754927059267622225850322588274489300922970184263608055888128630548051097515976397615218818374846978519161347349804789779165877630597547281374730137796541104368443295111237863925)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5051103673118321141768980502529,9926833213547353970521852645325379363707007397627664711767445912824063251611712090055449612003040647990220803,227315350190566762419493051415436924933,2896650335486922270927977336381814061733895,3644646608061341673967591004168,4282249478101933452294198662470003727112935433,2384862342142168785574967162769452853565450,30830530399281401352353118770599948,96425601330002597275434800569462985185625886121585222656366610,571203542324484567502328329885949227640501256104539020747509653229588278430283321824639449955138739378195,34401264525766285696563237355788308,265862475835275876673440246468148992022,372204529363633854591404245344308795415,38944752108732128964168327640389665,334986226650931677965631449019753175112,30830530399282434243885272566241391,1287211732179710479923571814735222447685150040179251328,334986226650931677965757481639330191518,334986145461851586929980538401551292587,281816538129596146542946794053580527830,334986145461851586930250752176412170477,38944762012252738341072510657763567,351586728002387962581041538487933835505,37484418617267437644061476641085684,25962128094038233131441306458691831,3248491284690277327364642052345,204715716399240931513455381269547981051,5051104882929962807292138592508,186104251986504738041974677508349729023,42090562382721712225642074846662540811777272082869948189819489772869459550365193728667171587950707885037181835521,271056646346356330119220254646090812027683952157549589649478758655132303609777009159837956,69145772936278731734955738222617690085625003496784169928325420181098524733271859917450998037740028680285139867909,265862476172035466043487901105787509000,4536115777825355249546074102025,21905774902143333542429148926023948,32291319492581300620417374741436685,203386325559850936588259100740848556302,36835133924361464071286379633547535,36835133924360283479665662222244112,36672854840491326993900825301063953,3169277632975053047279622986003,4199373111055454801342875605268,3644650234838854561045811730712,4437085414222491824445734689049,3644646608061449760358647896346,4437010451524300507314308258075,4437086614293658086721343985948,3644646608061449813135206029597,36672854840491326993900826643241246,42090562382721712225642074846662540811777272082869948189819489773965585778364034882151968543823123197134112921887,42090562382721712225642074846662540811777272082869948189819489773965585778364034882102444897622609912992274422048,42090562382721712225642074846662540811777272082869948189819489769580946969336019332595162695938398758325878626593,42090562382721712225642074846662540811777272082869948189819489773965585778362041040158291170308915391723045230882,42090562382721712225642074846662540811777272082869948189819489773600611798789735565491192844099155204990478424355,36348613619248818930112118437976356,32453915507237153225034192329906469,5308427139790646515001352919334,5199432795414176724581936765223,5546266388730122256313482352936,5348166961139943741889718917419,5348137943378281918468561475884,5278660957928441062175480715566,5149915193842761513585971796271,5120233650661538181613068163377,38944752137747086486667977705920822,40891863459698680045194426265114935,5051103673118555368540612794681,38944752137747086576755363416119610,36348603708474949819458535864703291,24502874146737336648951355551455548,4199393669877974005338281744702,25962752094399687139728229582412095,34401432944849288853340232105466177,265862475855098636879760462186579237186,15578039514540277747539672810264899,20121338833890586605189582050007364,17200315324233431874622006917044549,11683361224067790037721606395238726,15577583899403343360427663064013127,8511596051710976398041439469068195866306225178181716730797524852327758280520666457400918864828744,69726994863764462557960010419604079408261430033189797115122245685693744023577157031317122978872301897,35374988619123491063346348387080522,42090562382721712225642074846662540811777272082869948189819489772869459550365858342665064045887159788567322007883,265862476172011286936547585587996531020,319035409512424133236744013890695731533,19983776343620637429534239202425680615553014094,69726994843389625792736213218559928484905386670540264331737998318108585873059361180950364862613559631,41657524977319448158416254658033963592196535982420,134471621232004077869383223513994243210203210651989,384494083804714915624560374593561286721750072318474157021416002026583496333656,27422946905149825990960749471701337,26773830569670458128924066040617306,8762981469831269181649889574099291,42512980422099431470921939364714844,41945072953197184699051416328706397,41863646123334841000422768004667742,42512683230651694453989080045820255,44461359499843887198057044671306080,42918569193049693629332559803554145,43161958108293513674419926818986338,42269532085732840175766247762401635,43242849976383154589251181092116836,42269294315407874408901713030388069,1039013189845401800795985219384043013396310042205891020762913694800046842404291490793166215526,3169281252668782003083959245160,150114232941360360520389986052459402809339215136967949103912255751574836598774286424906127148197615977,69726994863764960002842976474749417269280024445637953621787409833780568842823782692506432764958480746,14151953126166178239683131009727262818079879380607765371441878533495430833994305071293449154074988,41965017434389698994899431035885241410077246356043609283158967218520299886,137186285935,38944762012252738467190888383650161,69145772936278731734955744190860606970781627412416467132783433216883440128748644404584400829371989850812001130866,344805887039256266552459877143859534330079412902870615571001260225336211855685514417117849671318215891185530413619575,37159692092102476203906832300874104,135575673209,137184647546,2373971973440353332822661843203198518172028,388070205934956382462777727,36835133924361464071286388491917696,26611551472500956498200064340236673,319035490404372015523870596959331948930,34401264581377316174745946485430659,99063208324,69726994851541251082242159091906349254134087751739421655282016401542632498904110458605255226774624656,289786876145961771415217476801295686033,15386820631307954395911754894024916194811340024493829016752940340064203562899288402031454359919003,36835133924360283479665671080614300,8511596051213531359430912193822757893153760373224151597578873303115010746459276978681971667474845,60127369418424751415975881830703595336475321593799335368310565686898784147143936014241720433239409735342221269406,69726994851541251325001663683010600753993330267207336239143465549735550950491625517712552285203175839,2824649826625587335597751313562497305232010550500316082757642323790447236680566213851411579379985300014949416486740007328,72151925799181246985300251459544250555344856798860203218922133369468313674065330737865401239731292233611369093537,8511596051213531626250263561023724274185946711796436656741878116567930454308372708312502344194466,8511596051213531715189443603648560752809422978313314379414470400842287439490496374890527763569059,69726994851541251810831958186558796839087861072605230961634442072062809400647606913765510744515910052,8511596051213531715147830379705374370480090920983439886277954759190275776348833340349511997954469,8511596051213531715184015849465561556148943088391032133733848370311085538051146800640156835617190,8511596051213531715180397346676895425041956495109510636613433683290284270424913751139909550315943,8511596051213531626219505845419571400590681042171716683872822402454653224208343729491591047518632,8440646110385286988662157239002805918568406176521673393776636835794818967388174638476367816324281439319333289,69145772936278731734955744190860777420357033562168546797704911181567785583766745363253435582480037384161622858154,69726994851541251689326215051659499403208421913165423179509902246363325366057962297942165017413654955,69726994884134822321401229297563141979653873661078913385917759274252613718396676239194130859075672492,8511596051213531359430912193822751309528593044140992702160180981371828212993611450579725437737389,69145772936278731734955744190496527003064709361371147690175501386572334301444469203018720755653992830685646264750,69145772936278731734955744190860821884519300691587589448963154517724401239440856969230026734192296422803404593583,8511596056187006957368428262648666406327722452439645049579125234824262177564370541340524879649200,8511596056187371207785720586849463805435251862234640500861447510984496892391196585894000856242609,1030352308396641478108112775263871267675028678275398874991849256424139219495435656145685915819091188357554,69145772936278731734955740709598167016012805603911852421217273814531345658006834885982188482075817335069775862195,8440646110385286988662157238958335423921396591749584908995058016559202567574282259666870196228617364788320692,895967623865973225473573235196207508290001156866270310863737166964588783809889719138775082369862709909941,10128661091753979621208217405381753744273206930780763095833603898499256585547369602323580577024603945139542454,7339766774710052663082496003592247308900896307011751399009304129450208607315879154110077233120928322633701815,571203542124207261893243739560391837783797962946422052487579068181732477688388669247177395420824590195128,4640544229233920592755315663363467602531820197377035058049297868358601031178805915436219052758692171078056087768113715641,10275445003177511088237765381799772835275287876677985437065697098478214580573184055877284224939980346785634746,69145772936281192458778870583054238905700725235864327350429854451337612634998895500365716733826450111990169967035,69145772936278458328615146314370312375209466930099455845499495646300361064510148730085619438628776015857761491388,69145772936278731734955744190800069017474979528702313613116676215735210370046366003214316444675696625248960092605,69446386386874329200806794454816684923496552987541427761387205140912515266656633540438271227890248381176857336254,492563410275735563599641049159687588776368412282245265959441314179370469156253959911911390784380869586038929141897663,8807608129782866974004706693218430168894793487157197427109152764558722214193930838491985930886265726658779584,360820133009067404452422454290353045987605942505013107997307896357227945252775514393326790490974777278659823963472475065484941761,265862475835275876673331959958191184322,279013818128912916393611981183219221263748179464820327341170782767334236804759951457655236,34401264526974473574346326309706182,126048834611672275673406401143123171080888554461792474623365536658471251628109728148275218392728213976,676029001627697357432015566186393421344869224221028548834273508210933509234617670118081039107763022262835085798644185,44542112788769777185016587359525338,690804753951345287136620238818512494427904021300870360400218129302040692265220578181716170183059304239454265505061340,229281494487940585331246072351856140502450566891797725142051096332317669528363127911487978,27988463682609161508028244743088349133840125189381666775822269040705751865400700180986,153395109028534876949672834748135319521906785130178180545281532472775046949290054312116936892429638139,5159888844695209639769773316604,5376892614970221512096647376782106113325435325664620707746495322217316335219717782784177046695961321386199518057433504255]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12277832061847805054972199401841402035461525530590966683691010043680029131764289455626811876762521195776785998813332162047155704841173647757214042606692876902358697352053419892975780165326679605342339435379337214244424725954481758735935833853890400701272270902619351337149292350670558427102485582229287176183317023595436821689094880092812503212157130105905179221695036340778804254296295974540663919304194547421968552359364071493841893321450926115667033920486892982507634730078228164800826693253046304954673588131362419776638538788737834143170340050089490161001755643584253476849820887449132236798510048541459555998224532670329893272135827427787657217600843925232962510761559416298708130027878409222225650102563777387144035780643126388999813970124912475348737129849711085802422272989633692438135058915863812250847107411860222389210003541124637833230267201187873034920667214935363820171595762296645743167017470610601785351234363741826816901788176387413085109347041756181926108690291067131465101515605931506289597639034551756147194737324184443044838528156656580551658131606178748423849302044801965001396162399494926985426396411440935661271567387366532367909955859874649263367444098392097420076663390345553320231181540573837946439228133641598956837310253021687526261009366332300001569746508980550782542880080762583334121366213512380733710380056007597339987990994800482148743013329294843577979588480191262632323373054207512891827124280802516830045172108382135160097811589165247343415981466304630873733522728034120852060905038737924510454896069615700266652537535578574915869917059691865010204513649367414158730597734959073376572301571969677668981913021423086668192194608052755174046506745237419277319672326758857417191994991768179691093970498581081005722284406437599630141197917212153715967767661176199557840319265045403318884203104192314607015095498765847769883839069643499927488817184336684615400689026164016600461606388072793281594905073924780308708379341846013867307200193897351213851762783450715780627485749014137091813584563109006809678867552859811548838872207669712162461726630202412503457487524271743088482379334037594841323407705634010771281883019213640735378763730797347797094658110321022004523615251734373183095632556591143062972489897530250507613384906478294251943459542870397289463452229897546789841887284012184274163013779015415307689041033965978408576913996809052497507106374298895171870399480049594447716351541255591096184447815339430794860861981711760036760458161807525143796783509899320070230272258328608333219720322047959745790350810160012743142108626470092438498423187617411024044445806165903826644784951527225494122714509731104285903888577291668073049578221996405033085620030195190820839274978100725793110604747979640593984405078607366513054793229471606631782921160742431076075634405720848435392605176820290361722721920005515408539128106206738839288325277499228671469050297753045814260301089501370332112782293535787605891545943026387365890515605064311170236098664942755712735038933452642722556937553611190197964429201229581402192649009233473026584228342312329752060649732304635064596532679627307997059094185457698797492775516831956539772187262488940235821206744321079951193375211504495195705805535656284524046824733859013063759724729803566972262364363278062560392297576694803212535571374834558214635583385345769144741590243922669605641689372984468306255225767273918982058550958545255472205411875916186462454775484733623072321451740494814467430613786828905041098798984184335203247127673575650964350300466009014349233267100396414480663515418650421446538780791909531081516285250512583051650412177417591606)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4437085405367838472092169280002,29856974723800044570458016686971395,319035490701483669729015770914042681860,3941850151993125098955074542087,12850002088023929865500946185214201428459984303261067876877,32454083870705731396463146419362320,36186304748655412349870524664224426,69726994941174813719735488542210734250924413044795345998532022171317972473749247517852899975451122393,265863855375867962913309200400767261403,36348613582981044431769426878962396,42090562382721712225642074846662540811777272082869948189819489773965585778364035693577104499637735444887013268190,1211771632513055842871579116777572489257691062253838768205435348995794306983866007414109294595923771923168,571203541823825934336344291125976437047016382398858422309906850942783382550544778699540879018912798317281,4679299417081505889429453139607999684909256923232934702773979190291033897787341879699525292438063024974174946,4679299417081505889435421382695334416939322307609804082264979659551884392672787682137070032446766901457165027,4679299417081505889435421018444917124615121510210696552855184664100602070396627447422243206402213425480571620,4679299417081505889435421382739798579206451726652455340508315816167540066784393658728221744705805543238900453,69726994851541251689326202386899739071749547460088937854269980794958752561621270482268914151915100902,4679299417081505889431940120084930072711364050915427594627612623111958632762310410889969628226717809610169063,571203541823825934336344246655481790037431610310373640731087615326383568658165969201920783354838267304681,563979546506720717335901170555640845630100887024058431706837074624835367294393836075058583444505216667575629583063786,4679299419542229712561813576156819760630996003390356807208249429378935624822924794418221378859494730004273899,4679299416808099548837544892230289269372690238518851876849444392127365136076154514320926181185398597595798252,4679299417081505889435421321986931534885288841376619494030013826976670672293427643017932228106007988794399469,4559598963465394182907173330580055801352692201108939111294011291863731475729120365719460397272336161683664584381617511153,72151925799181246251046558225977816449246150296205885567420366459911324766405739225199213735705412522500417493747,319035490404372014933664860804813429492,29202631740250242312155932779720883849965817581789711091942142905718110775640066628342,334986226591504508646749811319785659130,4679299414620782054088803352836462355333074129334228068900886322270375472169631413605117720778127084582181627,8807608129782866974004706389720910678607292323102933390495453067777454028543315771631077774468828423621024511,68704889768535201986064597818635665707381624148831894268648192,89619957403798412567034081722401143220389522589718311141951096237480021866687170955250815016709685062845926106961089626113510355761454052661573940517634,2373971310124390039708249346681830655826694,4679299414620782050011747460749031462943250459026590821757346798033718884592707731034996164269378471962188551,4679299417081505889429452775187132817178906378690274042213213559119966177604019251189476863508599185342569224,38332820824733336817826275930661301888576035288471312157631195015863797282875723494403012915111964041789868972810,10000865737349224862763333200505815499650447420584117369210361384105457238695630585516066000885859859374283532,2357306247030429951114795391764,2357312293725581489278889859863,281815159004983350592168292084633475867,198774839040538521262847820946224116212067358317348,34401264525765547826800286557707045,72151925799181246251046556734068830444155700239998388528632162236427652806641003465838599244602015256693547572011,2991094064390740015298436864814,25802961178855216438046874442779725763341605613448466929751471188675028276530951756595,5051103673118429267748898937653,8807608129782866974004706814701932176403554548187543490944088664632633166120059881616989107956341514656914231,571203541823825930855081539897644863576945037498593409889353192339863655336530011707521921978034794109753,829419474954409802416448413734490844494884033455875334750361885503,36348603708474949729382141777058626,44542449573744375997458735486311235,42090562382721712225642074846662540811777272082869948189819489772869459550365857693499204919581058837571516341062,2297891166231496493352251136839,16714508108865358656111707921324873,571203541823825934337012128021841298544563990080587250270221793949381667116951680367100886405593870474058,36348544258338844324355649970379595,1075147203240287192897231120770976809877455074102486896716824171286816863962395485334816798562154792983373,319035490642062547105465872527131679566,72151907442232792549082048267865557030929344774509442371116072217346257541917669705626248505567993542438966893391,48253138119920250615624071932637761171611063091205379530555421282901128280690468202190333551917550649762465815383,334986145461851586930250752179633396568,84176445466034818842766479356116113512220547504328750419116443504891938378620397704959039985709745129470409415515,204715715834702797636837746145348459358,3179183572912907672899575454563,272548616055594737075990627272295497698261672292701927429740373498319416259367294686731111,26043871829302538359198280382487401,47371563053654512606058,41378651200962698039232371055106923,14117824871366348321472746102397804,16714428880702844391774112766696301,350926332983410195683655685715863608176,94525522935328034531307398668119094485007107698067248419655587284506131730872538877416526208752516667200785451537138176394006286188830838789705377618803,338973829469033928835085290077565066100,272548616055585690045659428279827665338542316355101152712322473579502316459694598887316342,41378651200961074779814674208365432,103857689066295273790411878970000269544450069137276817463647113,11374719524950642685342765600684489348327611274,14767376979867085314798589668498318,136924845225330047798064499586089622416,20122190606767415188096556566322066,2776873610847957713745654954027850215725972,3773490297352181487535102892950,2249014550538033861544410538759952922267833560025021959837511866740340643307081676911817530263,29938936276057447151195979118975896,36348613544294532688310568200706969,20122448155122922497401251033652124,522114914923042623100260616833926203008482861007192680499910899189921070537217323341462716345118081705986099190963101,48253138119920250615791130268689231906894749515771053386930106274261423060343613442970354541076733341610287405984,343615416985061271416071563395457948577,338973910638288843731310175021873175458,319035490701483669729178021446907075491,5358107963910847752079092587428,344805887039256266552760266624036430576892318836832045772913644440692112895034609072099786869695195546128381238156197,2099763927886437872923593251754,34401264583795167813979602882272172,406205100536711702266479934282690269444238194443281762778814299028067208141744,36348613619248819002176310619413426,8511596050217731582585672934247069678862036905081417903714918430249679834057744091570762888518579,344805887039256266552459877143859534330079412902870615571001260225336211855685514417280108948147724438528677250177973,571203542324484567502328329885951878436886500707298533905399673756909680072732940373207760757028213496758,63734730825566726452668532328785165132105347099614729056801330097650750563991914603232508433950222407011337247672,25111423198109535113332885581654124277511383157483258131880891,44461359549411616743750903688960957,4496472679249391230081975819198,2436540451517046901664355392447,3169277632975053034082530237376,18323802805700237831698493282499018451796349191473491635050702332089801619029007266798972816595906,8807608129782866974004706632576754287956990897556997372556984476386136747116558916403204847961383395162954691,40891863459697646595110361531947972,10794834846150292915297037800674564365531323334,379111964865851286549087353459582008122379077947864993018507925206041900405884347172480264631072816760962509984189251610105453511,3016268536164266604342101360234427708220789828257075796936,11770703287353832675223974678889524558792222426951321033673,3111248155523408427162036134687617549167142306159696373264788335018136979468496854068667433533575151343011993458590245283897377135562,35038538817942037804790200459853601620010088159793401956988978294097794102917964606282643715033712597574031328442508279651275,287035709996586099699186205144509567439344576712709879495942475329366554342471816979610778794960956585569179638663307512877521868,435153122846040751122372680534862246407555690609691903788678695030045490551757,2060145019929749903983484869582,1039013190027549266857549197570874054128319917121465450129245050236445702524440811900257180623,9456006026617632002532508992797327201161812946,204715715834671364975213941032007900115,41378651200960041708103350944766933,285804709508811731431063030512051755990,1829469187283109283948635401617888458548761580006671668355650632446326249105167500994696190938,319035490701483668695998102786307791836,980554908393378670689491459039,314022468031065672253801445035781408520683315205485026575981402974448796916968311772279067555255290456205394375187426,1644360044828190280121169763623909796027363,43811946043038317049765481429507045,4575734694490635975088954448870,1023782637246374174374468139226923248000974142375566313,36348603679460730058631044003797994,4679299416808099548834063629575420762877602562781824130968741199071783702054071266482674064706310863967067116,32291636445128713828308099138690029,69726994855616318652755474847134076564959775740882031164746160722376900152065937437139266623548955630,318191527587935050942166595576057756552216139018187606165405752554423387822952256285488283914245324456223233364824167878733863919,522114914923042622553447935647126011616347220318372033165496298022323024570135626799716881956735574330624343366179825,289788985546274739647263435732494719987,11585384204358427621785690873969712981181186781244608206876609362272931596423371888994248537278073771328573246275984011378550982691625973,2572472060365311082754304710927015767171036566293404829818648092589273605980600272247805907179487663651171285479844846583,44045426392708423395071100377240362059033928528443982909827624067044426910739198534341649229855319492023904166310884392672248,42090562382721712225642074846662540811777272082869948189819489773965585778364035693577098453975619703613404847098,285804709479109633116561196507926567931,7339766774710052663067078861817087241857804920845820348996444667196543787298867389044600241089832366387600381,285804709201811064316636008327815830526,334986145461851586930232742179170425855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 482977121211768839447316686629866852100795870278947484500005670446180641387074002641686153571268884575340199574545828743295762707844306755799157995606937813330316439261352867085776805024741371361738191510800496558182433298890581877393776195907402224878311632765687774036174915784792115947580096753088745495081210691125943183352198161252833361981040609528637530911520663261721856177695760715994883675775745489746426027373376831736409587773098259758696096307495524684809582869827832275945156332916458108435896747718258119925686716759855614754151516421359270800205955966398256662747119149189422468951601499315022503351263723299410989694642002506201336293740815227430197463342366205887427412074943105578821615035038176880981849462865419611437969767283475963238351209192398699367512904457184411217273397385315027865440948029815546032448499645670026466635082052872174793730422332617800651398194916408743383773057902419630195623562488179804017145883773044915141363397986365687976285409464662036616123740536544803071175417633136306709645331459932792778559468031953775165740423885426785660967560381251264609845072188741020226865709486858858463454429297001708907252056717563196342279137984694959695667667049775656255021346218156392033832563189459722320138816571217393721793776896330146687210073732964725707998271093465321465797196115985178444385311888213832130206340981473569924263315571941113641424823785275479169994961383615659143119508237278488791172530603512770824514110535788862721175792978815880107552745489544190647557881546268552928677912344656767556517811285555791073775157703899344676121577849991116252276392103079845182746960589240205317627550683001931176496328170366209785241914900383738888728348764620577113342342097550661155289609412763313540258024491449795899671271335583498921268561211069844523128364059185342877130818455749829681540946076832794428040835788329395724329847784390320178635587850444999059743117882957469747815489937203757540397252460743367657518764155121983473112648944359396212040850817041469912262590471000616565444758796550415869641535172311881266849422626417677550472122230857215981484239295365915002273671960043730457080616753135234303894461743918615612810173315865475936225127562326466595661463717974655003369205268483980069773250125659605369623798337212558737744681044978694674230062040701956547990776430053971370082855204959953715662171369514278036032917472786705081532055969393076419814832066731810555932105053909046154528211390723167205363324248458517983011823257081539551409318493808671204260108096309639963666720275725093529304841472476618101429912065040217898560495374773194501026438959046349341213409671945790162637493858889648407783393723714221097163698519178117105367414590294538323035668301312222957246674094959079681002231895463672169191538190916076599541058447238290538476251489974175170589522712650364366050992430651981042196232393148798794152196442952480285624792363664638126392481700679943408020273391913860855140518268556048282179541549858855107074730304975693518823613534646778571827735332063644051540174680599065661855782781454481065039608562622374459530187791434255912590541492743919407576669146906772613797438030091985683340408836057198488321641365830710143945256216232434302426337571125021522407874877090189225107801206814799171598871930345540661894914697653650119559376641716136046360011927531831136945899250091788159446809282107865329839403704109561608962172961730111411671207334494065500026785805552110989245149447096530453911564790897882923654222994333)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40891863459698680045194425459809280,1436853423636632838570351260198528822936215010345360386,11196291815866810011968004041531986138970037251,25962722369331634527283676212894787,69726994851541248957196091014448565696207825260048769792539690158413688295470282241970830173834157124,27748455833808976500777612638624838,289791906777763158809924318839562705992,42090562382721712225642074846662540829870448620814780206112730041089378442896262238063784945188315991846959553609,45367538330288920593064527618752346883515163832466021680304647742379398667761782930619302650446471635608254995977710856150091,370992544929185054825492289915722586067831438636883688119507282435943507879925666076662085471605893602992436350785937123345275987,2177945404801116462586411520497713007828054,40891863459697646811283146866957400,281816538674303064078691374547804265561,291121621422635216531779983057375403099,38944762012252443247208327810128988,32373003811553373743090384714701919,18172382338860182934565219375718212633240363714642662732777537908969947031369788313426721706105556944437705161103191646045760512449420393,4437049137593412180396773514350,285804709439495551859429021114890132592,3763492480381030438511077399668,571203541757047808028407236618529330790044258025715598256720259058983857582718156164273893449483820735605,314022468031065661589719184203067683894839593352865604045969984878727117594861846471038672514762912764310638360108152,40891873363221060489675868712213626,69726994912656807556429151200394779733606017460813238423349739769089084965345327422761229704241880187,68704889768535201986064597818635665702545920870373377569823868,69726994851541248896458032691795843914759254945160549057059879955072526497752911977139484754171763837,69726994851541251689326208719279619237478984686627180516889941520661038963839616390105539584664378494,200727545039799747142255444528862796928,2933674095420884761553386958674990245222907607232094027374322191653937242554336391570767519160983090493404956353627382173272658517124,265863855068857623359001335084450585734,34400779250852296318503275804761224,72151925799181246251046558225977816417583808994886479195408048514810977617246353356721666729118171326527299493005,334986226591490001536878400371842358414,319035490701483668696016114985794018448,72151907442226777542827078891637211652831954625469030149608754119605408796883785943802984857956877088982007127187,8190643952946167132606977139139656251252033914356881267860,33270094733348966928147463609381932393109109422865346879931085591498272574903857716373,289786876145964189709578563828674337942,13070103765463135331502226614322835946057890073998031690904,334986226591503298392764623382986366105,26611551471292030678585439728966810,34014232647260450506971616765847073281657789413167633436292456676602256541,7339766774710052663075533538990913177412574262587294959980157447264697908753636181255457531428723489339710622,12506642325757639942623830882224865373055101343640457780383,26611640619901001400292555427683489,285804709508816567281951479211538980004,34401432941222658986463332766325925,1075147203240287192897231105980347103037730128893047133398081445213000961339555431913399072867892693408934,334986226650931676047007867593627016360,343615579333458902830439810956124036265,2971918885459706912625793555697110895952799656189517524113241585500750230713801899,85080734054259977307366579462151871663,285804384990262908855224656473099803825,43486635129164976250902078178892978,91204278293473875996579984984403817572757013207816773668609203,1238694775224335290225325228417471114876572056322430956840322445326050076499570197742919344308103850499252,2971918885459706912625793555697113453759098169447223040771061655145816062100511926,41945241321511058780127383565475000,252563705030939839641123597313348869305,3644784439772255565238909705403,360822198849347080130616976580582875347949109354870673825156985876324776307644540447881483743683376094349764328946818393936338108,2613538739502035671181293859929145685843133,223322418399101006193233199337051942971602148009967204341982521269076305477969182716337342,13350957987695836958792236311054253169755057117858975266704661755037069579619925214890643172105410,1238694775224335281770405020889467338316492378356917124652239510423284079338906168554015274800026351049923,231768110669998565020079770557183826798349959531184288966906191446218329454905820652772548,1508709613137665801482099936108461378678161753276816582,204715715834672573900997509266607873223,204715715834702797636837746147764378824,319035490701483669729232049253299264713,353595011656118440685056017081438379210,10294117756187306909178239715400099873887635326683094007826444168210904495982568403065325195457325049271819470,26611640622318853075550610796059855,3367464108536527704703445376210,40891804034951787901651199498919124,265859879706664532434231938141869579478,354246563187936337726579473214343552216,4199393669582826097960979569882,169495880129076463734144585420824386780,571203542558079628563767825789775587582764597088881095112758619456820288027349594734698862523139301154152,42090562382721712225642074846662540811777272082869948189819489772869459550365858504924334829438407438871455440234,225985959915694349484389001324849700203,4697656369090224535407524961463749380028453754470596966834142910504749102666052205310334978644112067740671392,1644360053834124871611786127849506440715682,4679299420636389100233290475820755430230006607097967875282950325474771281720390496056136550849928950891158948,4610503037946189583395686409600532285510245267214982939833153150360998,63734730825566726452668532328785165140246978441516681925477757092591934338965229943253819238822376948471547043240,784063083814832641182738877632880862010795,201928716485395984761383363322796950788328399156377809345950244720548096760660689966079404,11630833820200960450039225096189045105034024557768617312478565811795575368471334688078076789009740874918930566358201989611019669529009631,4679299414620782033695564352648109904314597960208152362772972062571746476330060870075400305134507265114611185,1536589825793551661807056852160884434783283358241599666100817429533134420503594543030008600528140758527438721218517501029657456730838137537928703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17974824976385907362492171223486312810481981884542444007177343657532414180859624657032174319951729199973213147869799597891735691447865335148520671369961343687965945153996380969670223732508999241786285430798615981956041623784773561411861038161254246369385390400167453971052336511584851339366482124440402105136941636301465026129834313633291217740839578530536948312309285087398843785487231764075827376342655869069839776163106085515227437670795112035886833545803600641701561663047467816684810314271806422590762249810383282028434834718905865111989596091417647732156592775923359178114455297615711483484002996257535341016442622204264609832177014128981663246674753903051475717039742492227437196636313038878283275476953187827827002054492575268645533431085616672189981813520830231070395704237718503678005664012549032914458934830832039002812235283591457068163007887926712729824558881540051002919986428333013779049910101435050746194551157341614429573940808309337235977693769984265112304448672298849151190552315065130291111833827171257079075470366878737552444486413426169812660811918196568213359069514899947965449727139811230634845269377502558714580493426421145419209568008483624112227358561890739491637811030940765606638454608854350711050286141897228094216574805434362816081159257497329195086656343138714484414215843781917390296965242603704066114469838604333421358506341806367201900834577701734842325940831993308716997889332814635071545318267892158264452214807075772307798014817121309203084235053466983976172200282802920887007828645627678092219469029385869744537754016706067862240648115629680657863977519297610503166280572927640692223068046236016195058880241315680282504714185094433533080560242498576079733286136046011131675332630647996890076980313606200678097230746514086183410183752894262292383433264655116680577803192151728707508048798344952117429075790151573428734168790077518387397998653122078506149580635209716230530265605140536268173129981715890571872975449361105309910150984373786863408121314500887997832562276557741915705351674886134086736819657130699141592829607242734012276350450076043657243250990921707606414363647491922357467108300163407328918022017031089399631263302898686947319066925211052705228389974859094698120416018033626024271718082944351832302267198586933308271421460433016645645094190037735352732660138134771362582989055087215917944991075657210153061334366398381491247118976291770001838184459872052354547319020273115581295460858875215021917221960700268090848575610143852379188511552798425467969263969938055620947219429294371718670499664220001505463924581234185403655938741847346371207243572592751237964071117514936024893392659841189907936225632481752238566688142578655320502352098818519831282209642700606950324199790693890344650197268866872955676102905115400396127622891710850961284929381603189043479016688538302035223845729629705355562105648457934237675264636649653933918956740173909778288264419391778498702236215883633510852977168576563236134485158810286925519208693218895178262970689912697623195926160919390716674654118089828328556041010350757878613134453348891571517956223307329340105943647571098293028980498883743310731322914584048461021)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [571203541823825910959784248278070016813531637500657171759258173925341279949011308528390254285823273967141,315254382392009683716631700782829652293272977810653550498414242676212204809976146852567879172011432716611451260870421,571203541823825910959784203811192988993831080561363014103709542162395770896922435280034255915665569455929,2923872924840597328651607569360796778831674,334986226650931677965757479436548841275,19983776343622016633375197667468509182659305278,69726994851541248896458032691796019164286020576338258557581731215678421951745034961584602496041590592,571203542558079628563767885075325277088656653957225419560967440331052436835318382936981874574661676801857,32373003811553373743090387130621762,1768274060123221135123312484494520458102136855302016570642441405567115561447959815506868313923,93547479525061543187294984972177153009730143657834,571203542558104073992072966509602351115935554768311875241623236240786161669069579193611436285778947317701,4697656369090224572075169124552100175375763266206219749169191018305362898904209762764705866407115300100218879]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 120219888334016302008618799810067699522437214872376801450254774333726166219783827973130514617560877033806469095382077755404456868426042554367181193756998425281580829198444297743450718605358446697236576376165927650586490975726538652860517537892157377451889221411212912281581791037548560445771933928305984338139386145990545606497116192266019539707345067529600019590771003331968669304752490250324728673399882914413624982592896107492133191888795089707340864002844963285347146885102338626264964704577324124089865240216905358590651237310511753765368538935493721726586097770518965769039692470481705407037971893995224670834902494169684370776511393096769115113588254668405169107827260639591243555339363866736003343605505863068261931874990178071608607362959570945767670266849548694966190469347520845286775249216582974871627982847631858643329041024949015348782074470181275283847164004277259760828866822000038951632986512778925334289722335303079073964196775843997337114979243341002240910778487806876409871984372602575729036291254850444587866912381374218364653546077093729543018104826086567705474957705541911574286179118722506259352109263500021821008466546867127105116223898878918318703831849384331463928844900176722936113332600964604257115961470529159285841716318552232626109555240987486207562484316565964540973460577743323668522316032848792659559078222889435650382169764691682165035747384147413098459161668253432784533993176817453046499585054255081480988535902201539216136262347177192278726424621687117648970342169582995722714338452183938983744293276161832124826497577482265374430647745016457311289365432178028259494520174742370215947420167675292309197624519680025652152050566443015941857259016392024766886682999366153236808960998365485808989224471173530781903567427902196673556306874248141394154107720907338178163147306111771666004224293802676287181067860836723530710158652075175265367458334871737672266026045198935000998681333837562116694993871906375196338284587232347947335406500425106924576370133110651625061225653387989767284730602499522520252659338236903957600789622112053319496545403213127158637042148896321014923824972745794970732548333443965183220432855377375548879824891489489175817156554144483763489906296734077634242401551640095354885769979452490899458570270682794514945093340972619904243742448063331242947563835378062437072413608367043315878696904008750683636621772147583779650820723940576654930423181040961280893664227495428244737086776182567623884812298594014712803314708674409698192520520773938392707970712144200774763407319141252204213676024796758269884672003419495526234767287559480276772629609027403547280933103775427273793262425224850067653474089879759685231399189572077186391677444478624698851703791249413292997997752791241292295272200228655398581536687739087158299465163521566676171892384126176103909872)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3169277632975053031883506982915,40891863459700450932625502382071938,1039013189845401777274281273660004424516648360734257974588598776097274152229404386322934767927,36348613582981044359694239849685304,7339766774710052663067078861817087241857804906035274849702369088609254981018856112854380252346478976796041530,122767958524497757786780943416641653465276790022496132901622974483184851083886849559230654733197877569,122767958524497757787018085615399609633637595523194439069368753862703398866178602339847658063674843462,895967623865973225473087590208851706227120879855560236900156478110035290829250393936615110715975871340871,34400779250852296318503267751665992,40891873363220617479515155763831118,1595389806252153703421801825166832420255186735115379023,1039013189723844187327352653106331747834394723596466814034581004518156459348628603435796144464,362783067072718128982640814904432303999261950193666551264017705025099784528209,362783067072718128982640814904432794642878907221050742126889671883594373013842,7339766774710052663082993205382200414406777147850004943916041137557151366584910721356973748093493844358832467,895967623865973225473998194016381886524264786747980889236079780147688300818419649320100977008062096318804,895967623865973225473937500438506751574816443726677137488560982201862516686734977648944824342247595155797,109371047835201809750192045312037049351806781500730176739645253224330830769491273097844601212626903382,60127369418424751415975881830703595336475321593791107845523959656688009301231149261716806753911241836025478226263,60127369418424751415975881830703595331951861689334064678975722213169673168392919464298835929862419754035577987416,60127369418424751415975881830703595336475321593794399658107624198267457010577310133308073486744005887148593095001,7339766774710052663082993326828657095543051689257889547294080847756578502417893164833817638875712364965110106,60127369418424751415975897247845370496541812505018090191038469810021613404500268836965574977630198143703025033563,7339766774710052663082995269497549320719942441310495854004042514798994798227109183363132254905315616670982492,60127369418424751415975897248938121748419226859636148968591931313384673012797234575740749088147820777093294301533,7339766774710052663067078861817082718397900455575131014152970938085565036282317446160096864099851059744317790,895967623865973225472055525124156157453345325443759136926558726636871945925103812856188195391404201058655,7339766774710052663082995269497549321272122608719796370812987490163417554557414416646227377779997570173608288,1366734840804053956537292051786639048024417,10142324025361441522927604209820002,43486635129164976250902080594813283,69726994912656807556436563706781235160752746153440926154332220338422959403525660855864302479675498852,285804709201811064169026026941120455013,285804709439495551711819039728194756966,8511596058673926703665667871141940885449953282368744295028841993180494858023806881942012789530983,69726994843389625003467680251285318699956574466029736115322264580638790192236395300622321795587383658,492563410275746762870765496117558499209007592850976204821273898985537250745412965009321599073466596624278401509859691,45284906334190139518202262635330079881035421916549745851961184879981765312590390605023763227519660118137065822242262741000556,358114513601182221869309931478880645168811963773448977950967064410881011053996141549165956928830943663745722211010049861224604014,895967623865973225471994816721273551239711682757786837483377002557649974717186085307985605727688931254640,7339766774710052663066581538580677455215649530369949874294781626486457781533131754828712478050697667164610929,172635677521801406469727916627671017962413829285571101409896683366094766576625813584552543924108825261634857110531791371408351602,270789598507585867264348557229611399076541356604205394296035341431273355764884378036329082805935942789467834281900171465716769139,1220808805828762798640875327469952993289368694227907527530921996130745002405431134081370064105476364706165,60127369418424751415975881830703595336475321593791107644656704124314224858485887719071481438635867613176373813623,14986323062072480198597941394463245473355795411690894864524651949736975656555524442934061228466559,8511596051213531507648406466488672064775187065004043043392181499709659306485923943131390903689600,1005715116232685631791312880589242575168838498875855144820519277087624500054259686719189707382679197032835,34401432943640362997688000956506603,37104338720414120239467983996621493843757687587433782817501607418435649428859397507605687455758999721897423716794818980061695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 140008541782150805273755976740350364248648997060352136660586215888983166680772415685920361333319420319722289959361846268792614068974774240445214543057551924600424582657790155287851369963464715852772466881529532208343819158181377455804481540130670584603821546957156937311358619811117328975534544456864939291513660642980832580836148998578429057549455475311688084114450010412939982621609103891093663916083236956410809768926572540395304009966111043075991751223837458951442896280845904583258731330762062994209483486869699072533230078943825296944379226302984253061908637779846021948890979701877315758288161381726813914597134258888433303295009702071024699059779260604207131274795140516521368438368126102817488788496647682422002183232471332155460229490997339431125364202737383561570467600606294236074730832402085575514938247572887961864839646833067041805152092980761265680851328539661298575943687850975263641822523938367866021708574639758163416792853764640572045468457229400005578740950982901047599012221715961048393874135150510445397159081435243074256921510434209266520567026107631726335053661886281846271362534018638433699759554675081613839371608314161172876371374785500427945627393833914819730428336834563023809485501173001906557501667583914092780009698650900920740699204798686816527904406660395426274529984791827769518849996394369897960429830865422555992208868803038644900109014612810986486665358254692090623638500578893121137515453335867611280239077754750076287837535650596676152015789716241887427004333602216760061040843817764100328308719153802969674678006379375190012794547787215001387627377312185587245858794973936084650523272704350912026455753293096240358056267239802539419464920219556736239227029425756511919093351391869351867358539095962049219696356243852326901998814711369821871309603422950817005439881224824866731072326654608911047203485358219478412225036550621707846757714186931882381097799410915918308750781210895915308758359881220884368716494232461707394917553360483595596741615738558012215480588401683782069097548694009947053065804250114812937611458161756620325478928898527036797825514023634081008583630858540128009819657882355268684559885394032725884180615128132396858347208451937804241967647351245246099594504252988947942319876746829340525363800915354315306159582846009275867263748097639331801893994096041900951928088766399829685386914654502368034734556982513869232306015466061371991055139936951524768920448023743611371735292770110243242191084399237367809656593620424213105541096548999967621748431667080718977242768720218985883521732585531947869488234879959901924845420898682599948736404549868350099175753900736764798338543334112476925256453784185087832271409159208207112229190107468559325666416356214861186628960219037761263802094132042286316799563352898042668333500016223113018787221189107548937597334061003181043304623237845674317821007624713581451689913678277196226082756278854468075895360022796523003858727652292499284601904276576520983103418837422414450264404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25962752094399687247799226938991254,1829385139413144555490704155104910163064293715275749130740500124761997760403574100113280311961,1256648002579694838039850464363894878645286613579610706690098128240151944526539988735458234518725619884709,5457512813586125528547397612206781351438734608620707527944416110427942935323818535729754025952439921974319201669276082855,877157780488672334828135834133506958712728154549912537324553839272,8511596051213531507648406466488672064775187065004043043392181499709659306485923943131390903689907,199442100303353386801586143067024868764095366044618946423104112728963725152553587463168694,87771946927969566997058068074473444204597017822144348070795647450874157226695524905625514984301765327,334986226650931675751265480666391519952,1307903929471553170879286455484167805656597137467812211741531477768284382291108200921638118272,87771946927969566997058049981517600383179484720848196112810148975946470536694615968343218775962788743,14317759063947192393405925795826226466360042404,87771946927969566997102544901500333955098543533464169552651224576390336007723368433557804491582055341,921570135961639312625655039363246561838274156266141229982166721454,719027789233926692839899545448592182339021149579456895444094862297144553695441257698884624297865873826788,186099059659946522308851758686101840869,3238090133903981121725113746838429219338321176623138799891172326677834269256843669389675742825204225386088695875305055223,5538029581334445368355474005076212458513501542676612782088851339854447246489711640176258828648241925502481609355998798842,3039018620434015581581488454082385381126862765454908224403911918517716810582957385601438196708000589649639547137592250379711620948991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 36897440812392104779937157165219761346858488133467472873835228365249697821793726758522336988533594881167990238136521218445671599035518072641695021871956532709932142728025103878575590423561800706760241581836319909401221380732149966911654576732658857269755117523315832014547694986807116400900652192298401074578360525316399867620377236454959924639599189671541252550493004719645328861637683256743773062941310124845068487971295920035137862293317676219463458644264383151215894818311121306739272292212609252818530642795339393457510948099363194856895983467583683430841536425710646918155112899396270427162780619420104571468317278557415109265082410019159169057275726024691837430373617112473817120583362302200909093951532914458722597492268423238344204146701280741630231977877957754916985319022712485711861741015488160610920634645000515105976472513709611057660040509911508757020581055636550966073711593886745908484203620771518952762489414551947853705683938761325983671667258128999590356203963500590599859064102055255531403645519406199268430754917141396833362789605484519091031549152278175870706736184620147720267000223484521801281854729801402365162360193396614751417277208202769543507468043071129697381362771376552621359740191685723322951424196125402954953365244608878622564227947472767300282658886631195815222643427672918947808639653926663416471035898596871999217468254476038055314105183772413722012350415618289762343885524230608855696998788824736815583746945208591536592539582253305110422476601894835914400915893642468001040490967765603050802745793897974436212815022672266101941870413710388896213652511283465772443478510956734108369351133855498782110097288229372576251462192240144610671221378987186262883561365886953072960473205940579278849378398918518130498196307050011758559130008961079608626234009990821179045236209127242754740238066969114188296267689392479582816448605495146917097603663925398109689543777318708667346846756596735580652417660831300531353345286650321833510784180550156685402298808305649086409064641540729155190898955782723971122873940057185303816543857239729446085088075439197460542578275107337987389904455429729190560921916470141012534809873112186242184596884556164075204428294726404794729306509414916919165508013121174673115217864076792651372802840037402294058971282167697281435144543430514662847300948444483270625472455610942803850088610604918208430380329984189455114288529889907972668733045648918101970352281902497681985576228436827866515405420818832230768649079307840984480311850439836612287476333625397308450089293151188970942881596319050965975362279508605284988286558909711356254611838460473963002407940515718000748344442570052205930768080406494355085599184823194652373229044913601270476210733184510914726007104737341481251631499430949837373126312600303766647242896878677500822062774135075846670322390627357696551969615970282129851924)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [26611640602975597095728192390702326,1307903929471516117405982058872109353835117806497269450577648169727276147664159903330330584382,8511596051213531507648406466488672064775187065004043043392181499709659306485923943131390903690559,151202217946687854340153861533700719818416208742917091165838044101532229053284884056069678884612220224,38483200975581104387685323539949711945352936564981922759209251070590999687095895586707857980962209880399688082753,4697656369089490281699868717602070621243358227965334641008516952280954854332304321754389604177248625988052290,4679299414620781944073442153214088829753683668009997540995793007287019618150848998613591426159449924465435971,4679299420635788317194386575260292559435572954168622678922374302128247131110054273244649557003404801162192196,4697656369089490281699868596118568613734597166934988577173581052207043902406175278629386427107172837989918021,522115065303202432034183549607486854660660506354058550933468923184244246909336731644920429476931762038374132571284806,4697656369089490281699868535476864689400182414818709376523480972431775221504392146716502038048663590033007943,38483200975587119394058444484189640351130167542105888939125513310414217882726735312861230150965408064978693498184,573444380992369419152815938860464286186191270191910558277463114326665287802220724736549953725000673502537,69726994851541250110715034942550987050022899840277343065904479934568780099522719045315447469251863882,571203542558079628563767885075325277156061458745712026924751718498111277912088794723133200299803583554891,4679299420635788317194386393142494606984660791976177457258032830505215248990575151985761429357634503470851404,4697656369089490281699868535417576425391751937208912531979171245734439461045416235608773908142920365624108365,69726994851541250110729856329973363523037116926358455118109698492605982091719769616068460349845775694,38483200975581104387685323042626475535566294409599674612388410970134848889748178146243881087802712867866312549711,522115065303202436682091339771386586838553429716824844350343669375477103028684639382800576239406739187599560465818960,4697656369089490281699868353292367779229611098589358041314581747486167770461325662534726684261921972220437841,344805887039256266552459877143859534330079412902870615571001260219346612636597112872989366301905458078579981679699282,44461527909256959555468289969857875,34401264526974473646414918148334933,571203542558079628563767825789775587650169401877367702476542897623879129104120006520850188248281207907670,10981347369720773794107275695395335258475724432272170920873948935070313670716823411641007315461540,10981347369720773794089182739551513840942623136120212935375474007383623667388263602684464510117289,27098388730156734698179630943643053,49455591922306468234758092858671339730965384056425148019740481300963761578209940690986475527218773306350673962461,49455591922306468234758107778368432024564648717892592424365684316475296366115154260587401724359055285065948964339,42147160134039970164324793514675106895118267200476604244952836641010369705690583829886424576989680817931555631616430954358265,3258490315605266834989317006847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 47059015410168107184827133529281565354276027573934847390051140975314407882430279332323042379155806621255832679751380033494180618108354336279748444300832758322638792933948335863143959147928161782678171724186552858205546151168686217731180452444654451269542186408779745003299170457422769903623783290040163569786858157594098257579087652878201454031420128673457840141859519912753945711550668441056616350313079514603798425213818252308702692616534446771877294793981761527618506328396838079497769506763504768110713890974681240122678082081091080316132184911098759251920975728196356589992007270183625053560561053826036305068574098361226360930584462088952807110315144066052894383111514257671627099755780866440379839922839346689752566789167132583621635686359644373502434761439122634371300286112014225136262441839257800428620382275522120125706541052558588006624968569027956083192534680116205708470452021991988353172302768484602640504702341609244051769083305471676531535793129612702607481978235493943045123369082800821400494967845180211765799464222443961847756047319738570140796452001801484579305435516133931174112586837367152000458156616336651997665871685735459946802649032248621079177954155435008929834787866532299694292870759197115700535112525902012213680894154075661158968609563542874779065068764515388708410261778012934900290864893478871592514051312618010527122462340194784942342886061833965808704571850411562513540184680855571577432572613513140398616160769293151919551251990818509043211621012866408876758998478779783958339532193572242458819295538229968546954528384887073738883852971148728618111104560448176023193632263591127128387957808976221751370625567007426535766300553290912678233517743651431919168913844664220811274734891042513244007895091089527172842026875941576321844426008652978385977765149806293221655732495960507307876092596964376257675805726642162829820336297535998392748042305707644600022413926178182164990963086341869641903804119276072600511873613066093744449538356484258045168379123422088998740655338375590814626347678817093285319303594131868951697821582422206967316374951817832206404408953898018649842388647724973664433831948525097777878208042004919139132837744141020930270944527970447522900265615997602549716060874948396097725937754987947360353028206673985377242323699199397575888352789685028775361431832053439243724163992324998646828398586687357077352515592903053729632060382477426469479743274119274362431296657821732355213153644215689042031383040897240309630703809364010154040126247021726270805555523285824459917447241755998647364662806668080549405498620760885569778770986838797928874627702989460568238334291246453643946715738150555952362869970694061911328992090924049228808188493496996038369345572555702694062219939652255180507262056435666195948160189177219254685547893925462565377560985657220730460836161542103778927985061927582899949577088734977566740456)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [157130338400843564443795387540773098955725361030657,4536115777825301100790985238141,42090562382721712225642074846662540811777272082869948189819489772869459550365858505003584753650442507917878994558,34400779250852296318503270167586431,319035490701483669729160002650351085184,239227959216129983917185070222305766944138478736319530726589245114147734931694529792190085,285804709201802601688288722337874257546,523368022165282601789496977220815014145884603423457717735964621982122521441732900117115310979912689550834460545623692,319035490642062547105447754770502657976,60127369418424751415971807758872372820983920976958988987256154833564109007957132377498166883310635655105936992185,4679299420635788317194386393120258906354388537581316036800646976038651018515257545343552800283709154265245626,38332820804573445018276267602913535634408384285791363426816453368074889819673981529102495475622533692692994566075,4952056379684330959547406395324,4679299414620781862582552197621281205040806432856106744835564108578470616693899034341667854915387780099057597,38332820804573445018276267602913535634408384285791363426816453368074889819672651895458518486716221406687688501182,80569084058888195831383324944459038668300454964183861152698309521746900837762817106128228230871066323488746874815,79967857157698094525043617911680968389292280231663331265797243033034655327333477344601521287284565535512571520960,78915710080615417238949130604319345401027974449752403963720376677788225684082132761929784136008189156554264651713,9853441257835171039791046350421576689215392901283446462794557088542812616519054110459810327590740144945211330,9706657346411806463047953813122243125004412741976676470875351402822049552449391082743329140191692101005715395,9780049302123488751419500081771909907109902821630061466834954245682431084484222596601569733891216122975463364,9486481479276759597933315007173242778687942503016521482996542874240904956344896541168607359093120035096471493,38332820804573445018276267602913535631694286297957227056392820419766493847015074583923620424834877910670291085254,4679299414620781862582552197621281205040806432856106867444189767135644246747815627224953916521564520243636167,4679299414620781862582552197621281205040806432856106867444189767269443273421128611251712183597651382602147784,79967857157698094525043617911680968389292280231663331265797257998080626159276665094176780637265576593837122496457,9780049302123488751419500081771909907109902821630061466834954245682431084484222596610032509884518895043323850,4679299414620781862582552197621281205372117222386641043312555342782579323690671573386440873705904069012465611,4679299414620781862582552197621281205372117222386641043312555342782579323690184746027471329823986676444276684,4679299414620781862582552197621281205372117222386641043312555342782579323690103596582016094576206489053145037,38332820804573445018276267602913535634408384285791363426816453368074889819667999029536076101197876302931420096462,571203541823825910959784203811191553349707816510755217875435071826177773383549482837671340645665086744527,9706657346411806463047953813122243125004412741976676470875351402822049552449391082751791916184994873073575888,69726994851541248896458032691795843914759254945160549057059879955072526487837300486198912597438343121,21073691100041133258694488530874617581791225247586727421176597413776131952635411360887887322503379117118691160459779575490514,2572472058110489899742979556991530466466525948746674987898082288875580681779193618502271097802761359125085063586770954195,2572472058110489899742979556991530466466525948746675028344586116126532547336171446202386829477866044163776719195564255188,5376638963953664965218640182768598884159415103569822132547317390996634144376897550736808742914143675626110589156792051669,4679299414620781862582552197621281205040806432856106793884403805706810741986395148132040991128399451078633430,44045426392708423395071100377240362059033928528443982909895028871833207778203667308394466488507167944276280338328607143339991,38332820804573445018276267602913535631694286297957227056392820419766493847028367756347112270123644876894796621784,38332820804573445018276267602913535631694286297957227458102802573105948504359104774916303765407233728864342616025,1191613929833443381265455751295104151804630163783778713116947566351891311469422619646768126377055037269978,4679299414620781862582552197621281205040806432856106842924261113415265098489241486972765694915489177536669659,69726994851541248896458032691795843914759254945160549057059879955072526477933780171915870398245349340,4679299414620781862582552197621281205372117222386641043312555342782579323690671454530896261926461346580375517,4679299414620781862582552197621281205040806432856106744835563743426085071501173302474680729953071163485824990,493794722969422166006766287685607351190166086412122316977376605501215312099915258633498552347933545567450172036851707,45616907014129632791349854047528613396882251217356344593703463935385368323596512642973549823082105431178343261592143792285695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 469633903881982842678060077652031043144880048860989993151928672172859013334016024976402164113330265380462219875699489379375752702782127394445442050244415006639501150330009716411828352563782613599473470476716070527059672308018644461971304956757508986758762164920481222357645283693216016872163579768227292318952528661706480743308675909666875825370297943241080676754253090549748011541959080175499871094853732371333153315606924762893475945772370089152402739384555569492468481276902950877279718654449557334593963552232826569960696070505957355018884642796169372514892568037844891186976561655271253884700437013427280051419235499507050352738140888879728562142882842200893115664378045565472091534434826779069937816349521435157283213842785080886183031643967447239637537696647763111552361654292040920567731808312559156894715294557128514107011402347501563434527817842265089731282741131989830777538850528294865342132072505582271890815387336113025881783132377473835139403382265497273911372059197364930668390952952754375164348703417995164042009258297316155779465689111111107107434403435357005004332944135209930538895676781634905192545186131144108613013794366329784919779338512900506925011182281313666689739718599696618999473947143890825966557247922141204247029200277215804235717100795820556557113673227675260855440359990940658100025219691714122468593069019689067488562064961962310670565087392545784081477018283737258460413038688139852979421257056379245033932602108621486535073452071580327656001139660903384118005354576880849830203475168190692342562400657352475263786676032665832421620254384379285685111241931242331137835472695904022100147664444489488693989555610144689393154148246264895986711158959243790412982335267401206396378910315916024758211514139281772462019716639808462193955893292424359378800267943558673007719430542474419039480946930074799902676141014586434029593618970810905526763812790328438760233277157893231660493664457708804459920664295646108483381091906548887922204139005702367879004342757211015661842522896262160646644022396415957346436396742613539664743681446525674864928179152728590370976401373730074373240153928912711575398599109162087835404504457218351413859184177732744883909150700235190444868689460687306586833102164589153537705632123828981931792640650654312531691624373881876722632452050358609755953742117874287249336290604710270087427503590021006717836806403179939496573247748007259731068887364288067220580949951082395395346648466007238881983982738373864473111993233551352045626064133924185427185236060230984672575364824608882282806579585642366729874860460538822089722488873392400808717100646465283379987679504136310267840278698473702641328798744251742877173702391165127153103772353545618556174536991041858242455738297381007145912548115282399336412002947379834977898370703000716550041044246056836460578937167447319528883428118996449517502298049696644623281918891065412832640620803433436439950162679957647081775079330853194372015756956923135518273354858500659567879379243800208)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4679299414620781862582552197621281205040806432856106744835563743158459793570945750057830837525005479157278959,189560776374935399978646897940262800132004737127606927642034810862596482800310873026069358128933001651448263168411510620832246002,1633829685685033891208933369017609859603352749483819250679430641623977155626293776319674165517,571203542558079628563767870253937854712183639941006593981289019555239661175971511201686495784630187305230,571203541823825910959784203811191553349707816510755217875434536591954136907312773467392862140059279796495,299840168737747357309643024,1414231471828594958297783344530942609440586669573163203526851965539565420446979373834005510558474696441628115787008272692727106349375,314022468434725911711820810386029425414755701749552114653436981545052022798599957188228826753626270797626313376115016,2540071429321400151481656359998985932749802003109800894149546600673234414852956984548782783275419859654569682800280297139779615697230,2572472058110489973655650141480857689383586854996090349748676001903715860718484669388998168046514231429894720855430244770,2572472058110489973655650141480857688533646979852102328677754324192909404369525187571697737139653832588472991515939023293,314022468434737110982978603605923030624299436241651570472146242994523946438437987534417557606329859804438153545230826,1219527934934691943255970106133160200895799876753559871517240250731071127822115935912798101610411560078759876857812114396432564191869018946251263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25949558652575109177918926296450856740166944562804541784823629688042532699440700140430158703445423440510189985370706545094942395048782765737011321755681468906840927404547675750948454620536835952151699346171328401934700229321648044091926068190578402311610941084401696371179642710356586854611085301427362691177532099879723780506555205333009151648622726119661965024034337064439084374119100218660297691780174410072496193378894376726611399728746119485309578106010692692972727882893081610048142034921606218729412652991916821525128245961173277000637180612150899790171324707547391892451615643574023097005752150520375114163620666004319850857458737357853360630957814544432568070603960816178471319228072401362620779779687186754844559547039311880546807004419085911502885566817587816412351533503635852026391308841599248082646681237478289581526130432802426992869820664848442868052750318172836142198890304961521405729508283401704482807477334478153592495176770579089412128305056352893553807936972888819988304889296059555011057179731368656706523965509528385737821302627101834270322810066714343704285651352031325354258640591447922770448578920206747632740984776575599462578038525351745641224693891247148255847261754216891444991589525267333529168995919152045765768532954827458694267958922110644503537721267039915072536805960274919263584690792112759268452786623060222809137730269474766251094902697640860711327711800154606536092242546541778656164969011655252220637862935204536647675898895255783136357323019972458796135299335542143321136353046391533007198660670624576585733943602181983160355697233040512713191396029412743884938605273857131946239933849805928330488771651410452859965969393973851465480364184211453568015332819220919606570433461761364928136427936360822359026765290801202354225733527692247769490082047145550370123741872623068264377559356267674789898416414614132494273140323167252743607442517851440437048525315715481936119553828701999970734141287255558453737173204018876439416853040174415440206053267018458291280866174599674621824785667738778064525026569679070020706078532013795955597083866399746550534581777781129197081803568723187901244692299120273488683221810139309104554300557847091591196902298569940845415219823569766996551822120808992399051468768850140429177371029179259159548347182822031170268366363064654007263514263233846270857474489778780551464901602054405678403604177834838583804829856443833900403038519208031110131233477790067895335899435204410782910311991303314666385088619019820974371934186686451261556341675785893487134818368059472836180975669286596882115060641096052444860521158818303958831135663740464555040122454568350864753249653201251869903987112897803321975943295793535758468905961555069941945475506404417327745704996168245159472758789410708280071681029432955609070204802846964)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4679299414620782005178552896567435657848341738119155417310785463458258297173109046112395261163038407942842924,4679299414620782005178552896567435657848341741410968000975327042905967643333980637379128093927089531057711663,314022468031065671159174802052550106391294898881182619090170054190670849083737208852157359545671236910690304723626544,38332820804573446186422705328680395852910409490390918034471426018936339047424488854127592694286722813057856285233,571203541823825928366461861978884994043723919389951333796561718425298934741779009758268923310167990315570,69726994851541251021281789004175275606587854121075276084139762171552346355271167749979699419250010675,38332820804573446186422705328680395852910409490390918034471426018936339047424488854127592694286722813056245672500,571203541823825928368404530871110170934475971996258043758228760841594743957797539072884952913419696187959,4679299414620782005193971131093847601753607583160278485282442160121969863258423070054729497741979475758918200,69726994851541249078612896778446204687126549899322966563086251355197453039434703837198082761354750522,571203541823825928368404530871110723114643381296774852703204125264351074263030822168007827595373198813755,69726994851541249017904493895839991053483863927023523381362172133226245121707155634608419046084946492,571203541823825911954673613999244666641565031450278334497340448304578049980369004653108098295470189816382,69726994851541250110677981473994978462680961700422940160837724518542357186015784264113407333025032767,4679299414620782005178552896567435657848341738118954550055253089673815551911566400787079985788815558838430272,8511596051213531603987424711854861876452763217491075123494114728667736739953991145744641747430027,4679299414620782005178552896567431134388477724286998709675446029954694353504023093823676754466837800155196044,230276140960753822811938677460493358198187157738088226323035927584216071462313661697632909,69726994900431110131839948649739868431956125004413511938233452839101429033927765212869070126619667086,568904797281274504813009260174355848963305076932228623402169158294319111516103371198313227373564027253657394049297039,38332820804573445018276267602913535631694286297957226453692941177474965112763159527264515901827829452056800897680,69726994851541251081990191885677128913638859097470703074286161120908681501735994567650122255996922515,69726994851541249017904493896392171220892360827684779531318471471553992880054725014771101862222473876,69726994851541248896458032691795843914759254945160549057059879955072526547258422371897165792596306584,9358045556782049847000712413574275673497233258069218562147336708097856825579003692465669131064242034511555225,1862167349166771109813520647898357708991131,76661109201158552713760776923298854038105706111483725686781507952565140803019436100167301311423057029930019826332,522114914923080699307690320700760851650042660938094834224325615014188597982879622035885899786099879573354184704109215,4679299414620781874806758198513728298458590803077192046925716520802118532117098818564239706821461835992115872,274537909001224836614307927092109443271961371609700036909823289602718584070215715787385505,3742631031423283509365082203563422768919208535948545311703623179819536551468608167,314022468031065671160209432997279994577692773391774064337414241022185587494012026199053748049194841644367167877130921,1508732997163863097923444534693267451703691783807183530,127612297530110479096301852871817931436,63885037550862884580599059737384789958245776043425360130957449383887178510473846252834945264265789083404703214254,384494083804714915624560374593561777365367029345858347884287968885078084823728,4679299414620782005187007573741261593403111079860630028294498243526412418627877838323252551501929530894953138,571203541823825911954673613994721206777552843994511872675123691586398935687446763144724323675588385680051,42090562382721712225642074847026813480150740804092051440373837173640526199369675092315718775357985502079888763574,11585384212481979188521294394342748119110756916040707738264521409249517569774016361996535792452025300709373591413995041214940166565767866,5122600516453381915376761631041851074037276314883021839725843607530174,1311161359510624735540790622619434290358677816387185347,10889436425475774924869294052933981991879453157419286228436626820452869425649334306323392754937674401789463291199480856811149546130968140370040433350,4679299420635788317194386939577406095160400475327119476345342122009288650974089347759733075485013947009051336,69726994851541248896458032691795843914759254945160549057059879955072526547258421633991374047195278026,63734730825571374260326131406009300450107083013244138396647507854842219192355882197547490371092722238187550911180,591068576146892775303579659957579022198452851261194627099040547819058905418522778898281719145408688126031899553540813,1287211732179677784901991516364742964950085630963395278,287035709996581173696841322168214596884856076342434334111974496420017715721170962487555933123415774511900975807330365245839485652,76661109201158552713760776924330896887100624680409689824781502371718919436265885058543329592534080496236299922135,157799550364090421091081467122854834054141472513226115680458183651357328705890231206868730142074665800757090299734893821461262122408340466395,69726994851541250960588211129040258753438437392671905790788107324834796737585188239507525670006794973,4679299414620782005178055573331024966580489197565754636428394837708026758570665906732274871571550129489029857,291121134793357533458217373533487180514,72151925799181246251046553747518609726172787813660090816510109883472070995857097513141865375131304766464944351971,69726994851541249078612896778446204687125545415919745363893685191933190630152620083456852381717867236,4679299414620782001103983620662053698669294987280578529995907925888205342016310789641679931804143175361211109,628007956956012599565091260054945529924088357809902538507483581380921498625785582203102213861881884746065543996484326,69726994851541251689296545137601930970434687173223843313371165618643844977512708864052590963805235943,38332820824731696246250900382432193454912250631068735234755630526533361623657344096246504305389616961338281667304,21073691100041133258694488530874617581293780572132761832198849463308554627781570732021452603534906354424769054714483911535338,13287283823161277597190582198885864701767618705103074372537705592084720545668950058319636919141874873979114648211754096723783758217244590245448624882,82978119970122924707563784639379469481748888283383861532551621788766579215960364908632363300965216110140377377531,314022468434725911712054478782874754313711553608397489609591567089305073989987825483242517849747794874989125335886685,2572472058110489975901137217944884668219728939246025550088075488382028676647208338722542647582139406512154770630611413856,1287211732179710479923571814740057855743388497766427573,2572472061417274668741596041164855523036645160429911488914988708107760216629549214837231236978434700525028724413657361338,38332820853848651367676991801390871882476462703110843949477459877364271094603114216935073089417016536185379597298,314022468434725911711854181109393737002877134632847910060887426040710986377160544193632306979921972768207469136686079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7462980291665594408120355833194913156421648014320379628680020339818654167116452907956690122050507392707856846510553011142589582565205341562642452431133533773801467345459367888512676630145632042800670127812180199359112322098378648409633194084012139242342557173196355456695444611885426374052143457881527905186573230180600053582616737713212697957660838002332525969680549882066841025818359601369582117146118015133830779964656878528846273322789832655705176170694439102157839364589596754927401943192919984662787365626982237502064285985359903046613454683877391744242277591838974396665315809760405660142748616378549153179312895744000844490981994912989243088546230120505574611669214262000046233750336057758580218044349307996389286179452833935784909259049610176698706636692409684089860997210111163365079440012781726836178085781413594971838510772603402884362671998395351624469842599685188917569807412597122668993737143894108695694706209235134681279524388805244072363413675391978640205702602227510177446513582848417992106546848913663367622885917892708968585290660455945448323226110964029302011141335238501826676936177153899959312077056890142975367572909971635013850590106261821012541991306669041695615231984876691937761925250159228228126696613500542236029215940212885772606330180022627503420049652360976834513486838542380783896959892886473032976123014799536546587827127596629235359822036991459229013647697400699754694417493903081771850926158217696431427299868176486745891949431161062026332666366151425085977239653246328954407225478332840550918551085643222221350794207399926362474207830186916814695787774873217823444061835208928840552477313266109264624166459748031155129669847616320826389073664180690898171638773018323237831788889442506346089567147076093849770559507853346316655371759340067371586012031892754514804933262387327133765178579735563891011136603342487721795813505643115151131504645790152644658568350254304529187037671056784143632319960431761995105898928585104121331931992138017488352949993184965809643051334722099307027910692883789587603223206640706446135437784300240460704437925908493734162865889764456127110208957104121740862971741804350298603186741624474726589060996098719098656778923187817912210730330982254703404841470040280300879897744632256900429619109688115858451741460987398213909733748789844074582790013362185579258883743413077485999843641457523642775917746143323735308497534074025884860836432645207274479387269953064484293249786159364808849174340085856645222972875933072799471999802835083721579433385335791121542112033022120415901083768851650529085278001756331658195212308967790872633157054562457742279188426551510497623917139964415730949249841782231139758806988916929154210100048740645008425946707347415800510499325699702870231044765545851976109839918759497783464290315019224355416810584680313428738174768347362314142856047110442711428519787244496216052323880597573644616082085113764649749262243951961608028559830587758658732297140384244972570516084341402057103330630573145709984166048705575451865885888261541378534646412301454044454239138990986091262027972163302071508)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8511596051213531411309388220960712691630644163034396455652860244879549165518972932151805768477835,69726994851541249017904493895839991046901042081591010387334171984994285626840686429362100455325412498,536890667246679352713655262877229624600501236302932686794596558270048524272323007178070813280648431611277235909143702,4679299414620782005178552896567435657848341738118150933907564264265692133908846636830311507421808028305960089,8511596051213531729969217802054882497297994906943518867851858044884670414883842546354126795680922,89206263197493826861121250604950515478524941851056873762497807135693947268508020680636441593550388845327728703521526810739898485586930361060208387665054,65538411529140311147642268592992754606832202599793395713992096765410787217020715205422414296877546852893130337442,456864139578037537764292240223991229130043812734499509546076992031529202363558,46299150691052421370048544569920601100616514340028531982642937622758749669598479237494443182722759195693989080232,46299150691052421370048544569920601100616514340028531982642937622758749669598479156315284748693023059650669554857,4199373111202884625542819261610,4199313873395001650944229485739,571203541823825928366461861978884883615782370941797990372841706435636957066680780347359414932629513940142,951961242420418330737934251030592993477305923776965490984501668433855617963450368028277608673249811606703,46299150691052421370048544569920601100616514340028531982569335931525624608356262981728298808399407943570233076912,379282642461101435863437677116789564216250485473513734001810945005639677293350744572416118325650987977451212900510897,379282642461101435863437677116789564216250485473513734001810945005639677293350746566258111992143874660819782043020466,536890667246717428921485468387371275171731789592243520234415485007617791424548504043523681936892283905396537909423283,536890667246728632019764707312469911615909367060417872670563804955809566998298429589778142425608573290991185964412084,536890667246717428921485505056506133196609276202649705418736504304910690450038574327136931748333273193071075443977397,536890667246715189176743392435457464803841439725978642330136911525087362917032258002895810641917026917241305769815222,8807605888944432684214117220198432254752117273816483761133791183273011629239925784336419935725089453628304567,536890667246679352712787505921172966522525834974506432079599494020324970593743406935457331603744174748862843126394040,379282642461101435863437677116789564216250485473513734001810945005639677694780500339967269663170155603465937407290554,1039013190270397700678034557572173706457647537520582566559448359922985044466900974316647099580,4398208346085090829735881870847564337414095056973476836490777830061110007297300550521134857519296537617417391904676490430,63734730825571374427208291101167073912986217986790382899050748146385892248707856683793375572058589054375529917631,18724300374933951196242914851890474011100203159828150760036584218837319534316879745468256905342144,46278316023663487127574139826609131850876352229268569440195066931042627865579151443819455964890801581003576410216363544652993,2429153810815574913672389256660337442892082654333768919296495888958536531764328134123094877809178819566156086070713536979557303823556,7780118508980313287679264200239273950583950454671926465079835333349932103722340372096284954029313682422901958,625317445856125722091889847539288461186190956406618870320172707015,1414231471250241600161290819621917495008637318852625441503398202455194277944709227867284691417126925470302718027876453662324384967880,10939936206518360909061777554004045803270205394251903142158122592024992993179112664348614575668474892370639591994693978420731583027090787078817033417,571203541823825928366522570381766495897026034484004657761877023597373360040240136587957030769702952086732,397158843565046374499013451078886526643201476891278593713231675277448994893005,3431381895553377576066523224211587072120873468600484798879629348489215360511782094,1236408824677089096057366801936643151693605587521744630439022144328541059132810542168158123873787439066319,299846810304397763133058261,1310985411994669766564291103975581675690805621500491180630514809505754619255545345599005115306434751558838663591523778143362393852327650532633816,1287211732179677784901991506458804208587895223709248730,571203541823825910959784203811191553349707816510755217875434536591954136744974250339121573016038910569694,571203542558079628563767825789775587582764597289748350645132403899565549569994920049974236745988405570784,69726994851541251081990191885677128913638859097470703074286161120908681501735994567650122255996923105,69726994851541251932219084990352323673452728042650378956903331848384497087171563505933703898019769570,571203541823825910959784233456682594450558343877086847050620063044031797356401347554334201550468013993187,568904797281274504813009260174355849148576039760754840267122308458639020800831817718922846414481450266744363791002852,4892629212726920901409209036005,4833217762395335503453110971622,69726994884134822321371559383505573546880138921137333519779022646533133329851422805304556805467253991,36835133924361464053129043805252840,571203541957333274712347627836229989976511362911423143312703677125634271730834419134217160675047617178857,69726994851541251689192795425645295659335167570656058947934635712383431032133354868781500799647853802,8511596051710976398041439469068195866306225178179158924499011594622241622700596812335087478123755,76661109201158552980803972201663291826682478987560953845693893449042539983775474857100376709066475322428341988588,684648190483192249759023883631010396200318872077108805018772659162844751182084319944175299114749878548783871964589293,21073691100041134084409992382152390979923159306939603191519762002745902677740946434651117611249105348521704789747017179049198,4679299419542229712561813575904852554401775654668609702611162506530448157709934498963002536607576688005590256,4679299416808099548837544891978322063143469889797104772252357469278877668963164218865707338933480555597114609,69446386386874329200806794454270124026595238160128461937255989713068154392091865334474945337557836904912054758642,571203541823825928366340415517680397837754002135264426855171890427864075734625277675711225247523963776243,4679299414620782005187007391586401126139286069803870141540951638454966941433741613141831396263654427036069108,8807608129782866974004706692966462963217685901039158883691517537658719463523998424606814958686413099838319861,9358045556782049863297997420587065388866338659240918343716190129425056967315144799736172911124431687020293366,4679299417628318570632169010253868853291850176935473586202576960526975316381285162230072927287050439279881463,591068576146892769288573396839066367014280118152735860930794997833719997822650813188432450526616275985984990096764152,4679299417628318570632169010090829971596888664655332393196307003085167159244427016536523763502743200383216889,8807608129782866974004706632576723530241386744680589818184347193160716820784461710984426322528334855457058042,14766861978683201775039059754233083,117650714490575986461674514142132710652,20121418122510461446139063028952317,3773395998924552176818978303230,8477342088241128132836987258534394351204413942221307429916316760586818510237266806562673708829427597616196863,45284906334190139518202262634729321298501362975321011808321834530630123567593572085951179984560330422323686379163458507746560,571203541823825928366340415522203857769170991968963304093357241647721936205680392922300619810617474264321,21073691103735523250699204470817553571674532511501000359278538078326638079119348490447841376011760183011574691414897097551106,69726994851541251689244670281623613314884927371939951130652900665513638004823031866417045881726545155,32291487871769456527934637291842820,1075147203240287192897231105949589387433577252485492760760798219793074629242350013134873639819352987512069,1039013189723755240910193969064628989017463147295937595276633262482492967996107249705198038278,72151925799181246251046557228781264594679282901335827844255990586665126577291119596389703627247783854198573083911,64636571177350511213421832280399161710413107783860430025834390941219275064909887373667137246628077369908357344520,8825953877871619002606805327692812315233259268471316687563315422846394828500033884646801722919833585150176521,38332820804573446186410481122983067671307743893541953740409508971999910357324668477846347956246149305714528595210,162265247486170752717097014977544277785407894494470707998896916275443715896720464274800628342819036421012177441570427211533705866899911453963,4679299416808099548834063629323453556648382214060077026371654276223296234941080971027455222454392821968383244,571203541823825911954673613994721206656213336732393557093041536901075181859361601845879337649010884324621,157799550364090421091081467122854595507887415277934501505794780526894090757694383716496523724477934839217872571317406839243317321354115656974,21073691100041133900930100368916655169498284055415672626305665983504892653613143816064351736848525866575569259760569091730703,2572472058110489946784182029728455168464914919818413161425736643492675697040898875846159781170743745105467560863861943568,2795163826837443120492247818266561053903483499256644581007066125610492344934606299172430782865633030455714586995111560538336964750610,8807608129782866974004706632258060081163652434805974295456551705083505743144638385487677154345654187175554323,4679299420362381976591536184512719764622792670395775155398559661044426277914702070988777978817956363167182100,529502791084855387860585273623083782309022317670713940008685307235641822468752192544202973588004868266194393108688149,38332820804573446386818156536561799075654359844372978680617188857487213368340661033936224870607248201225758420248,38332820804573446386818156536561858363919362005004766316469244696056510704177934938172175232230489286036986899739,1388517564747208817165958620460418230922525,1089500885405517821086594608415,4679299420635788317194386393120258906354388537581316036800646976038651018515257545343552800283709154265247008,568904797281274504813009260179826768814230022320138625530891716945219124626156518366318565834215607765348737156754721,563979546506700557171930265621068095785517710076604067305383617424645596614743461723635750762393887378744825876688163,17263833933490674321352704042588475715411397502130210124136767381676472061015596851946069483927785585532295004355223539694471473826737449,568904797281249867073932441699985027434034049794972093897095572789469521814096843622630422201126418614316760530267435,189559041062640119425394046903299284025171337481621648411753826917128548790048269059163363067893596924809301183194487352320961836,19262640425304832871420445433726486052450015043269574293687122946664533256468683161500805442205261837832874222846222081095700840263560494,2795138087466450326780112577271471226831877357409306602900195062766160615026565638025198616402093036349813283531011590067409853623606,4679299420362381976603969265422968954136541243722611498678822582627862286945254609481122922990778823213165883,42090562382727453825756082836002959430763569758342991564588372568605928561634933656449556306668128389910629559729,251163716889986576996186518230049732329139546068628379040303368135988703321015217858031031,104211184899235423679049405755962859379112694054707051573256138046461172111837726480316211094841032570805577655789622233858738776714787270143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1493198119346904162854003689662911388913148407075689844550113463536483950808603673110696773157413360718564954624520578282829635528951471640643792898830642628336837170652791678103304635265285157277201635659951939523432244965605265531231833930106323974316925134566343732986944935311857866545597664783023013875155607806913159697842635219347007977385080755988911641419166905863724108069372720397266292248154727089269629092447083041169850383603006366163164615121211573650773014218507613344864197581711807815247365353188450008007091479679979556995468929730618248544732937749630206063731246533973717051240090505739745744872174603657557282944681411803487422010283537228500042959122301133272542535743047492920916664544538365043321626997101782474045300835708387925898872063604177178082229647168912647921842942385790934335326694488730694942262982920471982743698570223456028444946877596721644438925151149639435164695625365791007056977303451646364181283736013692760230133737265340439298391175212755717458563559505753302876538891520336400084083736533877273469507438678850692789495760865566851584426747851377926003473927218914949732340880710112836391822040274291733098614616249926984240616837745773181811803706266544904778188444168551299945691702596123614369212923572996470810668958395355123481047335762475197835656928400981464193294295144324769226458109796796809057030109710524393512869510557232306896667875542820119338039281700084873949397589601904267563458315314344520527555758319035693697793897909698478625016787146457804563497810372490953982215479549772879759344287983966037251220383912842697600737531049449520736683572942243040248144137282516104522462081413290570557109082456248674695373689487196053345547845818920738726100499308907660736947116747014691118341683802887743725834948773000087876666997618326222258408272326406406309426383958829956223053305327350305644633431265895573027911793648803220576567467704491019698109444748908299089978418823615950236970039968382393421482147119636652692318098608276051268442824360829325433800260376340776694327647405259543440982823815854035183867701414509838290771988067719679497188469158657149320713366984279761004690514354362323993831030045732396137826909726892020637975505208080212720898482332148754071267562609651854242899275144593719640413496969149324768968901356670706427235482587296222353532075009500710931196567409134985877883215297812008803834789529263666313154725978522240348619588739157433089018682697958150430548021076472111808486538328144226573741333882942194449160811452479429275042985836816882058738033441006046502641928028121547081575123045024909670385994713940346080881268700563330224392154773565341062676325763985315419868482166095441006276438048161297836357621219424334376987111693175618193062968996183133856793370265169963893554263356302812218270146853273727311013987365114961294855021070542548644079483729502109463038571334178740976172410071841070689035862388905644855200487364044063865590887160394066349305562250031993743295954068348074143585376009383655276434330005921203226184254933375955908094573336566529889940759314647802469871182732521316064197577350932593648649495656472194520252804376344981777935413967533789270925380217905129427094758211270563453418281525518809975674725525505501997077180986941548323144270556304424038406365914046278410708968111921809913917277194705821)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [591068425766771036562080167932340485161090137456610658870273687730248734790284298847102642365513117031853721649262250,2572472061417274668736674326508004017528125454876307743416125629949616459921756503963692810128128364994254443403922222850,21073691100041133900930099548530714569419738541682058962433414888659140111402168076180723564753163535729922530370185819434780,4679299414620781899255168743356203581640078820137308572681070602455605339565899868328671389947364539331882830,314022468434725911711353530627355962096923834649234568622327247051928044558530062519448524251736341132792508614553423,5821985338843361303456319466726907496338930417561110697588627816120386581426249168122901459497349771241007038044666532556572505918875825968284557483238232272722,373700230187441755531248994280468645225130241972045126967718927627257717470491969529725277831718775644924687120124147222043537243,2824649826625587335608962408794051109049739466037601974690146252201609427295968731512489059095300949304939251751823978378,344805887039256266552760266624036430576893223462569655517303005139119547907924372338312960228738712393068742292123634,11630833820201538894184512122372792699799007069713680886592577179414531654266313402804122371907939734907741085545854580436974435412586489,249130264994542775632776277681023578554990106934740192697182583084496862136161366127801731285989210125577103697748596795124068351]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33866849028891996958167884668782566224368665571285561677617536109547147140839493920138647275145913215648668627842492847226291465001223023396911456963189527787621681791700789540202177807581771646327020971053977476132805257653851882408744093038336921591022946201604180989310542527520917931963363067837184567220563818240668236548925835392249485551261501779039495094440990433353571645409240990619069740174756649051647863118220739332875948875331813605310386070337897948792376470512816707145965414428063558908397533233451959801010745117188882039427892834736234262034140023969171717299746416488838570460929039999267810554833247765795299331273598903993033281838146864211942241765772792606563183983582807837062208675738926882846944498115941718264617689910298735426236926803593203249495502912927899980374338995738363434104000232597138762278842868548651233928876702849730101840246648261114522990041066445620372597847168981135799348962071693297457538712727896158823521979100000418979373651254629865959657701664897420434607268420661177762357197316452395408784767993635732077398448588093210029067275424838950459998976176419437940513351910448697098445385825392806762369227825990450866928342575573709269268025987649875357244337859559798900952790506740585283704119299642974828646114250622569262999133392421055189743065376478164923571199535241984799062622784189907871733943867999003212618450503603095150708057552920682140344876154432068754972584279477532363884882054381900661491318539619270189981916977837459913365247568906036480682188264326619943836891698776926060691411007350503071412121030071186835725984157314247127660753623710494837557537600509082515572891456474719867833126010828200646417242799396004725466845791417077472553539947867439745058230673052248893875922149079715535311528546494948672862327529284015272614424195243344553475813119614570274411799007044635626012057454045724418682218089230942830438777727402304731380635834110865032030704646523879976241617831619856336935713501209643279121739064917288278890347672092951963294117203651782201288280604371945810149621195516015068987617641193454857369017270966188177245506187113996482729038601277615414362386547220284193524592027648344383875476858859779181683632056043724212567060708030004617350566945954750387801035230859000504817634731423204666615654535025319699249456079754322989722056285725775657708628098493415129277952579327740939083015241719300613772785360261994823258922538016701903640484017307967294149561806540541889986731367637591925048469059654333587089685223298177937356035188549048306183486162025449424774286340696667999007682269955002810856755166389506978969860218197301540063720469692899665945016953117707716502216597816718538794798809761340853879271595405900962849166583706755870601399771077844)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4679299420635788317184439199757820721767896522612222579716298326625027405323112574321433090129019688955523085,571203541823825915435936268863227701865208833762317316872236160374094218498130927858418944378238970998933,13993320307821359106786633371475417101160296077916872624079926157011326729672119282543614207299309608134250964402418021835095778812604568,7780118508980880647012467151924391794325732043391825071015924568946260060377068112669291412057704145359057050,8511596062155067904643274943708158809192274189882976448371321980051904008482199641858378926928205,11585384217220263078553161236135113166578000270454854038463695806077142825212009398253379924895332490617350838199392628674365905713607011,4679299414620781899251189914527561333679790766180903459817360818170949197834966731919486638573363805502419328,55317554208903940965152298205497030286268961399657405013663772360914611847664399587492189056400686314942835569099,11585384217219849898358202630379833973809808038000162341501142162549786276921030491929388755169412736869105520190677882540421685184672234,31167254022617942090637010161537633996159034079090740239898603667441439046678454818273477500040029801853019903161649113794955894583793340452896220271338443096459119163359736319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17594329076460192694317877787790207528439731586278722725403503566087982560070004814800676902554418876628829939754168702637244325380935526869993286195032554176339390161597044512766756928142647471106936966065678690339400525006719257502670208153100037318094919659452626998556782382601840679605485543064123368844972867907513120625243326431361537430662741185457127851397749503770575934136929106423602432692396383312304186468744027942943681954580773962132718853525693907563983633838023191188240785615737062746204826577977835314839055512281671626392672370507057226230430312266312915723157036776395552456436597327266721048059933513879314395730270672147304288910908535605428354230731107577035111204286122678684371832338825825451024412662280649729605486090176835669021697313024702840566023610263823426270057913671644719329826511618043845407862654495741561365544921371086568839079618486489751822001390692562007679887732659181682453499382637131777256024097862131258933062935985938211921783816701598197787520862695020073629027964328439047805523053376981421305956652833481293946484403054951448791934370722101120316235064399441246741655622776507440137298565880580903130190684547506743823728881392457596762780048698740338582467303552186814165767618829828458222880491756422319803722323407302861320215928751314156398133802833595988013491329002795344709726548210154255539817859327087407073528174788346389718771940218428997474326221798229601830940832273653788105052219289198510219403279863338508080926568552938041935060603146162110502294671700116424731073448915053255434038086316123226270969241810800877528324385370827069234765689759882895643749399137302507480285322152510914024860000946751761116095251956501886141304094052282843322785834939496571333010156025629011782916600314224009818267734752142604913615730846121945880798597466571911043108617437124898943438229562411285809255328829316947551761543635762619817166685853110910937054235642962095873884996036714177772708067468112396766101866291558602383034311506447484696515745437000274652871734412849009917226254662081316230824376621606055280542499514734568744225457235351955273941744336578172350117512076686294430642817396009892151770215308857744298002711201809498286837304339305038926652392932152981345812220082958024536970972459211606162257690832100738837576160388069485680197241267533555064880117029427529888873972817848042093363109905416437520576558259485936435733360180854182394786528334846654668665171619094721214994033913702508237945110378811021210390645272267760583391295287018910771544300539721983154310891002809900727406163210696354031801399163329895306192789752249336945877013843001118691836781284614307743561834852954226637684342092941697874218230601614526037542064903110528399513873837274950544027496695325734403618815299031453769181018818904503168)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [172635677602495483546581606483979993382631814533924157754777833347116472547940493899316935091682136178281420697540374540048249583,4679299414620781862582552197621281205040806432856106867444189767224841783024067137165912558641415573653795568,8511596051213531426130775643337185708660018947159011913422288900227758564025638563817703029715934,314022468434725911710719393175303222112636042653251535329958162902400470614673404263609086089237705165013289678255077,315254382392009682076126736470777885493413800632913337646680794707353189867377851545547129567412688339838409424090090,8511596051213531507657453165279943373807338503210890032270925696827185272146408387207973881099243,38332820800092042457258682297554097099878100693214448384511348626739944322078379411149191501923395077105233966063,281815159004983350592168311875842782193,539353292633996563361737272150693201644197749019476907705551545850548878339478563509608183466172681095029296304600050,539353292633996563361737272150693201607140661629463234392954782257618944940014532011929171041741466515195684792153075,571203542457955236254793107165106183807641430929214547789812519505491029076756702822848887468834959766516,571203542524725202483856092325015071262433394668868103262237819614526342108228845387612381176196749177845,314022468379681944927324856712910705834818341602730000000109520883975219868386942823136611235343546779608445624628214,1335441431459760853156955267822759497469507494415515520282973949221800902487684651409742990193905626510087840819664772472181195022069264780735479,65839024979731807518384351206974467770133317108220655451724923137609850626881116212877854004757027409419030344696,296527564796823109579149079182170098009287433390352651281310533320133853975137711684948105201315773872819368965447722206073304057,539353292634003287790751169113353005606059765695545586483428552208578975429541283937775791786431370686666436321063930,2107437480369619087406848681116063217210103320281261788118177700211952126012684190183336527733815690516330352073373508889182075991035,172635677491536968164885778131712488133630142831889143932574319734337731800177831822460946052614426012796324127141219818398659580,113764010147517488523497620328316901947257050388932400066900601465382203444468385063606238439800500667841683050567445200039214338584051998588943804249087]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 749484406803577855343943163046112211064365926248347428038305379580510501246427237540024771243720060703208176656012728782824475258934483657163012017572530870208993877973812021167773702299593833861640373889589096272104037262247217067783408029296462186069951633671140011302895397932183243063113782167515647038665285100510456093134103068818150001710694939495889354277764280244833147750284212879677362954370542370320063443103597383289191691643067562240426720011447960005628410248300497452756524187798422308995608562535925980619583300476095649272614772799758242279332108821604928746398581048540072285053190163757821117133533937461948794912258859071912961146843734949023801950077244302919313811003867269179882594030667518739218946527625255933864757651883863819682628205740539290388836897787199976079169456213885014288667080595672226297919302920866707557394806421740393379546734161967903515114154200032130720748563775222527285486444081748899568035295671289532580955620618317697794828999545958404527441947073652664157672289805809183179139709606793390223535047289283436138366564035916801499254778286879630414794152362436434662439649010833685850559755124232630152548287707926599239287423046603957237594742316277755838301699277087689634304252939328587809484349496785388323056490884131785440980785133940711696679620287524487671570302236167302987310035904302898430703750017843077952806367983505191976704922126385847217637229082968846033108332762297942255365470596974426030003288675831867561802044553297238292484416614645788539569414669041272385168487214311294010089334401373053500800712388401724517778415075168613031820268389882663297835443513220916648891820027599364247525895804811786607117746475895764518087724902464887643586235002823083575598780772659357585180293132106657550042579261383304270899406195900700127806010437729201396853154056741017503416792675677377465994368099947254412258199749795764194005609226424874205490823335004273321737848773977050709285527780899099837155846519127230459686456989097745978341226311111149083730684323359506747969548457918020211872082276286949996896445917868961407785549255156186655054607199642193907905106765321112480274430144736162663740316634862304383061126243010449591937840138837483506516864555642354277512989057596296646013193037287027377642313769710159346263340497887317089167871863213926032187735684514169575648311331614927043766896612326389252581367197492729912880873741545630022156872531795303131221734700218023702477903184038703711114561146107941530881587908172788789697940064344660709540164949363105096904040178511765485549516008832530061966980104905744543790448292831207471311610529676772203945525787701732376630108746408310636815168428978992781263347602175440449216828387115047817998180274013576551899074087060929123140013688904604939702777644306624154564226343658717622852509)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [36031625726179872576563107288396670961372000767894238032941807822604527320525117441309690826408342740222690667202018627662849,69726994851541248896458032691796032644259354151658155891089274725493758869343986893963962635553715370,17263833933490674321352704042588475715411397502130210124136767381676472057723583180337652699316736832092522154688321461523674147877664008,69726994941171829658514845367637585427878745237174966629092370370403340538191701382913669788434806227,4679299416261353625387295689605477113665752191867711203908986800842888994226596291717682779400731404766655956,817974496384580047067699393503413940484587025051974541950737529614296070435996628610670256216772511307111044521259794119094610234826772570423907486372312537,21073691125899001392722939327345657847118945413676600232421362491454064388649881337381361835720807687205758847222533060670975]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 604586874681716844633865863227001496461827949574902819786116862125056186425461731197851831540698972506193740733605101217023285207601749552987604351365720528348038163158034669095848928052094342562525397768071086065963414229017472905031523087066971969414861986105589549755373334595957714046561632041218232369316706139943874830712403018655128154838856037004892951409802644239815566209518300009184289882464784347099018628023943520443313612006476507269379353668083129326950210402844397403188355878036834752388398353155016610016970009465861471273372039839672866966231766818411228997260321236838068954679152081204907252230836726192737790711263782699070564444122607859999425747918625705088873754876598190633411293865074676051270798508776288581047912371853744452350685402235132916327807101989813215439229531411227291260410835631425679859971826618687251761401646418112017505495548012615675630760840851096416679972036185277863873371768316579729339721826204456055708589145317753790209144515852504182977079526824189179755337466829493811660869393217358339126459021405753821041220074768447528103203646284400413376045785747845565881954158307968845116928477106741632499041601850709847764877946535102502333717057067845577108433896938654996764862547322849721252318935253334262147956687372743435370590625032765105761564117218142204500459047237829681151167236179642270101746672886715089577867650651533030498662076407714823839429890424931414732594166893903166533563197182155783726339284738242725524547078785302345574539291844900802319520440680381097214416053362608233513302436355040591558558906917691989572548052636036897159164415281893254352405678494756789119332515447736984803654558695945137713016285520359683440959584404594314972603112139801805118499518611173954944805796745960856629468812832460337578578935027662659431483708889390888935128315211825586730817402966519572788066937043334381696559783069757642200343389832769072580175748303176980223688425908719650302946184996899859900694537592195540342205793122215343452602655996879122669712228667252024434165794532931231355456698020039778548564714820963481018297653234662367409054144891259591914678904538683362724229835917501945901478374136168149512141876359196817443390837113738559875002705416331007601606187317500261685926799014285539350956486669236950260449233442542556841523073982923348547654338701951795797500272486728325747903949017149133072445133295697584561957286412252247340131064658624952137932872939623178122857877763502832447191731978782499817831243280585245680624413593120016439727075646329071745255560516933645896820140441291382348403709704839966985998453508079315503258897579154978331359166919489588650209985259144229162669993561792936200391171968322236371845561427673454517369753371714663882209283795221681034105223246487652943541025434809058)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664776050021639926913288574440075097763738377669246001241763353216097737960589473780]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 501 s19 13824 (Replay.Compact.unpack 501 13824 82168306760878291924243896339819405788132187320713809952469975491479004912601263862526234769584068024804992521784385197147625508747861789493531478462058311174030521128382027663162344690503661860991008643809457417665453944520037708600769277802825261708433120118771644686727226773657354899769471321169518554945018080223935831589673506494447179182012830913689124032864675748541967825743890412429248194609595600416896592472113557414497056032236547552100733277131906404383288882347822001249560414665703301377574171782189643065439233912275224360616563293811562057029257285441258836853055746686397721232650742811712343375163732188720943370149318386847380876309920643458277621919894699696065172893913132209083969563152273595863343833791284213356324791710518024470649757016600664520044456781770782086150397156242816090502640855917812207852624596775180653276532055966261201485979491350406434159500917655394527938711692907264400244509551580028830855351952940499266485699168671591704313325906281656875269697557603451165588307109928862577757523028752122719209604303788775249545573894230887765886666554532805954887645125326821818898141735314490092330912611983047922124749368159165140167543101985002038318914937746925141514866658497516538208189636425221010689762854346303353246461735542456010018848129378434699268040437370937470929339975264429971086935264223595730802027774304043232911169401620895569099077111033877196862742056155479560517676991079113537938422923911763699068363846674606144050898917085079678347761651168874142838875408197879610520596366718116869696582499397005526096485021385875863730690905512458183205430679199305357003615768513481486044661505378693586724705894123380969037759600049535315158747261979582279720895282476783631449834020043587131432876156078134711971214542451365609622685662876856748427476528958911496916511888512717807620471905313783014817031730344038609175277344503928663733552484406640370629926012574491716168290185245013497214342135941651915755530717068907883830205138048973569236081740038345371813047998424367837903611108111326214329738505451494090686429406318898297961693588833001489142199744087053207946712857925841814347621181980591003998899495585535502192021300296467813557700171068065478731882721005953288971620460573319209943249529547308022478656349333169403576333300253166315035870033499270442331407550670460872961296316646900099386644850653943430963726868610992951000515215904087904421354590916561978964539390954495666467244577521813161603457452802152804553782147390953930930856500830548658409325778029056761197950322763022759186866812507735738938386265378379703588319530167760163259495712748563737789308488572846828440541917970068931326050805061786840)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496453497234165139168359085336004577437000484899848200 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14324
  rw [show get s20 14324 = 61514547676923695490278496453497234165139168359085336004577437000484899848200 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496453497234165139168359085336004577437000484899848200)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496453497234165139168359085336004577437000484899848200 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496453497234165139168359085336004577437000484899848200 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
