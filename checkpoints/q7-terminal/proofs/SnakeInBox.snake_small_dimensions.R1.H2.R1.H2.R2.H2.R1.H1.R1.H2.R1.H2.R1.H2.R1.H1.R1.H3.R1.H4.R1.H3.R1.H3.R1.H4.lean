import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 22541666164741))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 42334217674757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (leaf 18143082831885))) (.fork (.fork (leaf 18143082831881) (leaf 79715733987337)) (.fork (leaf 44532435656719) (leaf 79716807745551))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 4243733) (leaf 4342037))) (.fork (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)) (.fork (leaf 48934106112023) (leaf 65426780774423)))) (.fork (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 31337759285257) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85216110796811)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 33537319477275) (leaf 51129237069845))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 52229017165851) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203087120943374598160) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4309287))) (.fork (.fork (leaf 4358439) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4276521)) (.fork (leaf 4309289) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698)) (.fork (leaf 757653760568577280690654298130) (leaf 4243763))) (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 65425170161703) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738222010401) (leaf 70922862567457))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (leaf 51132995575877)))) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523123271) (.fork (leaf 4260167) (leaf 4342087))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4292939) (leaf 4391243)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 52232104534031))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4342095))) (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 44535388905489))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (leaf 4391251))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (leaf 4227413))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 67626072629275) (leaf 51133398294605))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 4366867) (leaf 124801482793059))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627146567755))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 64329148555347) (leaf 63228563054643)) (.fork (leaf 66528306159701) (leaf 66528306045013))) (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (leaf 4325749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 70926621139049) (leaf 70926621122665)))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 69827243729007))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69826975227967)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 4325759)) (.fork (leaf 70927023808577) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505989) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4456839) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 88520417992845))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (leaf 4489627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 122606352326811) (leaf 123705863954577)) (.fork (leaf 123705863938193) (leaf 1030024147065341137164166103072)))) (.fork (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 99517413531813) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 105015642808487) (leaf 102816082665643))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 103915459813421) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4522421) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 119311307448517) (leaf 118211393167559)) (.fork (leaf 118210990497927) (leaf 119311441666247)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 123709622460617))) (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)) (.fork (leaf 4522453) (leaf 122609976631383)))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4587997))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4588009) (leaf 138004750229731))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507192090831)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886)) (.fork (leaf 4456943) (leaf 4506095))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 139104664576181))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 4497955))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 4432411) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 4 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99517815234611))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 14227767307))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 10200834072))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))))) :=
  ⟨⟨⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 14228414548))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550143057966) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912))))) :=
  ⟨⟨⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (leaf 138554572243056))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 2744331) (leaf 2793483)) (.fork (leaf 3088395) (leaf 3285003))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 41 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 4169867) (leaf 20335165456)))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 25301221392) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2695315) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3580051)))) (.fork (.fork (.fork (leaf 3596435) (leaf 3842195)) (.fork (leaf 3940499) (leaf 4071571))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 22482714648) (leaf 25301286936))) (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28925165592) (leaf 29327818776)))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 34159656984) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2482211))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2744355)))) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3530915) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169763) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 19127451694) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 21543419956))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 13 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 33354580020) (leaf 2236483)))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2809923))) (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3285187) (leaf 3530947)))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322358344) (leaf 20335624264))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 22348890184) (leaf 25301680200)) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 28925558856) (leaf 33354743880)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 22348939342))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 32281100372) (leaf 33354842196))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 28925673558) (leaf 33354858582))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 22 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160164950) (.fork (leaf 17517379696) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 27717927024) (leaf 28925886576))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30670717040) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 18322784380) (leaf 19933397116))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30670815356)) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4276485))))) (.fork (.fork (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)))) (.fork (.fork (.fork (leaf 18143619719177) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (leaf 18143082831885))) (.fork (.fork (leaf 18143082831881) (leaf 79715733987337)) (.fork (leaf 44532435656719) (leaf 79716807745551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 48933971894293)) (.fork (leaf 4243733) (leaf 4342037))) (.fork (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854)) (.fork (leaf 48934106112023) (leaf 65426780774423)))) (.fork (.fork (.fork (leaf 4325655) (leaf 18143619751945)) (.fork (leaf 31337759285257) (leaf 48930482233353))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)))))) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 4227353))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85216110796811)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 33537319477275) (leaf 51129237069845))))) (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 52229017165851) (leaf 34636696870927))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 713101823203087120943374598160) (leaf 4292897))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4309287))) (.fork (.fork (leaf 4358439) (leaf 57728185999399)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4276521)) (.fork (leaf 4309289) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 757673105447744466510940487698)) (.fork (leaf 757653760568577280690654298130) (leaf 4243763))) (.fork (.fork (leaf 4325683) (leaf 762625470141591779518863147028)) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453))) (.fork (.fork (leaf 65425170161703) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 70926620696633) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 70927023349823)) (.fork (leaf 35738222010401) (leaf 70922862567457)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (leaf 51132995575877)))) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (.fork (leaf 4260167) (leaf 4342087))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4292939) (leaf 4391243)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 52232104534031))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4342095))) (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 44535388905489))))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (leaf 4391251))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (leaf 4227413))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 67626072629275) (leaf 51133398294605))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 4366867) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 59930564993069) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 64329148555347) (leaf 63228563054643)) (.fork (leaf 66528306159701) (leaf 66528306045013))) (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (leaf 4325749))))) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 70926621139049) (leaf 70926621122665)))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 69827243729007))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69826975227967)) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4235779) (leaf 4325759)) (.fork (leaf 70927023808577) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 960700713901814876047806603268)))))) (.fork (.fork (.fork (.fork (leaf 4505989) (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4456839) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 88520417992845))))) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (leaf 4424085)))) (.fork (.fork (.fork (leaf 4522389) (leaf 118209782145159)) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 122606352326811) (leaf 123705863954577)) (.fork (leaf 123705863938193) (leaf 1030024147065341137164166103072)))) (.fork (.fork (.fork (leaf 4538785) (leaf 4571553)) (.fork (leaf 99517413531813) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 105015642808487) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 103915459813421) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4522421) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 101717107974313)) (.fork (leaf 136901614297269) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 119311307448517) (leaf 118211393167559)) (.fork (leaf 118210990497927) (leaf 119311441666247)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 123709622460617))) (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)) (.fork (leaf 4522453) (leaf 122609976631383)))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 141303956119769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4587997))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4588009) (leaf 138004750229731))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507192090831)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886)) (.fork (leaf 4456943) (leaf 4506095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 139104664576181))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 4497955))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 4432411) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (.fork (leaf 1138699) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 137998441078801) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 1335307)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16912638076) (leaf 10200834072))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 14228414548))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 131954818023496) (leaf 138551887888456)) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 138552827412566) (leaf 138554572243056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2482187)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2727947))) (.fork (.fork (leaf 2744331) (leaf 2793483)) (.fork (leaf 3088395) (leaf 3285003))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3940491) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 4169867) (leaf 20335165456)))) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 25301221392) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099)))))) (.fork (.fork (.fork (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779))) (.fork (.fork (leaf 2695315) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3580051)))) (.fork (.fork (.fork (leaf 3596435) (leaf 3842195)) (.fork (leaf 3940499) (leaf 4071571))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20335231000) (leaf 21543190552))))) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 22482714648) (leaf 25301286936))) (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28925165592) (leaf 29327818776)))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 34159656984) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2482211)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (leaf 2744355)))) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3285027) (leaf 3285155))) (.fork (.fork (leaf 3530915) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (.fork (leaf 4169763) (leaf 4169891)) (.fork (leaf 18322145326) (leaf 18859016238))) (.fork (.fork (leaf 19127451694) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (leaf 22080290868) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 33354580020) (leaf 2236483)))) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (leaf 2809923))) (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3285187) (leaf 3530947)))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18322358344) (leaf 20335624264))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 22080454728))) (.fork (.fork (leaf 22348890184) (leaf 25301680200)) (.fork (leaf 25704333384) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 28925558856) (leaf 33354743880)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 22348939342))))) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 26912342094)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 32281100372) (leaf 33354842196))) (.fork (.fork (leaf 21543698518) (leaf 26912407638)) (.fork (leaf 28925673558) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 34160164950) (.fork (leaf 17517379696) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 27717927024) (leaf 28925886576))) (.fork (.fork (leaf 29328539760) (leaf 29462757488)) (.fork (leaf 30670717040) (leaf 31476023408))))) (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 18322784380) (leaf 19933397116))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 26912718972) (leaf 28925984892))) (.fork (.fork (leaf 29328638076) (leaf 30670815356)) (.fork (leaf 32281428092) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,337644682622688423273183280481670402058,26611551472501694385986224773140494,43974660955555465882030788471492627,43567507215594198805125342282715162,42512821916204311943080085215842331,180786690887057399296261342489443831837,180786690887057399296261375476134842401,32886730854116157514563312765433374896712696565797,40161567950068951842328705229721640,180786690887054981592196065821307703344,22068687851214777970012097658523700,43567269502090665129625028923592758,1481004571746774251303190768474697601945656,4753999269073820604872522731577,142012026938,3169205089899514502266808700987,140940972092,145237708861,110339657791,337644682622678749505226878858565652545,26449559607646075569163022626820167,129667010633,146314006602,139865002059,212692057483959033993285391561339703372,133428187214,3347527697054309484932488564815,129667797073,3288099320137791868688260272210,3288099321908733349556975439955,3268289863133344097525284802644,217629079942496937877180501,1393956765137815488747451103605635253276760,2341300881777161219535163002824500014649433,212692057929625910616795628322530791527,49820596954673757809238479011425476228949880848299386259935390,25962752021863400093065534578921634,1644360053834124851057981014944967000494320,4487676795369708353494998202569534476643744772460865950016,3033295162142273008661095392833219107369967977806975936710050966671754,26936109646286007343011323707789707,220668399459944399538034935507264639374,43162096766047774152942870219264399,751328401830199965595201289394025873053751355124290013,43242750948432238402841872903016927,180786690857339584946068513693184037344,24848753968269500486951693458089730927574777674194748054192451017444004321,3343403662015026779974337445911629664847823531443329165163396439773674,15057351494542762154408095556535274868470464605704677299216626463579024474912801788413,9808594102168954432466435463579681858692618342852899377663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 281100419527873807615535020667537818997844856287203889285384463927403138693730543660663511847421398823127447555319026323052627238000807725669580215593273086542594169444699361230335719067319927516107607162896314462127547889846726536446596565406341885092970780514889094013033633633285154804239080336460610921349967443385877478800836151151401209927684912438198600661714858201535046545294267597799761274176648714019691287489551439118247450700126344051769687357443589916918232766440409750166160906760950866375485707579850073880274532389142583609454552635623463896453925931082163746486772513914417355585124597082481842646128788125669549774107791201269072613716083342575082613094544456866433133259487897309484398869063382153783348629545665460906766513019933025623770285702046391887956168842751908036315749253502685318411282090056039229593041164690362911414621239915946497222521329210922964806156845538607210385735242569129839996370968026220376262282706222786954772474913106387808224716667337699408253604523686331983136767551643135836347950187206813770595796700044831795680725058199867474281152907774124251592317506514921829634673851278535119793458251764696057776709035649349558058245251128973083762841962138306464248766027729442183071973297920525629833051011702487665170608891811676256053963765712942867510542553242746305344919392100329373547562825736913866046005383268183276989534491448738259035550323974811217697666123684657439145013917648944452785041130443197767380815584246701640628454763171756534294526617169604293514581351715714660334683150821384798292870691980405497468985938988906233761950055137808194475636147869365339507430393467107896419071409382459203712670435697295409379002397828824001875231261247864997037921049282946572758026085703144206959342618004342799647905964736017526089175501437597151664175183217378698638892796627881797271287186421153277848054410871814333576462001057617064233738874480551301137316245921597345561718132357789149827106944010714196533512627290272483323328439353793055597988936682689249641428674290529064846013245990179879948105558874659972911414670587485619325675751837080871390879747628143080053338193796012056143178820313459272832102338529463729309940793786787333381180754533730815992859990500204776041925680540933147575910524834454719901672315018007665948403244892791075237655527951227491636138291329055745280234956952780151564652211031797838274155010043006531316606616066206756535075739547991379308926944544124723420490722151917224044337812381096091481676816829004709614292494144077407073741364236354783979043398638183264689968780482215756842447474910407787524261884401783627527970955138217688493167355244822045065875608298363934164299620608490932602006534655090409763576874691677068099812315846433461870044381363130039069139044507805466583049255816711033530797012754032011724798904873412603282416803891354540538378478298847185749679900167020193704919270538888150233723845097765056727583546310734626558708180788049834670087864997092513103030408315382033628388347367058345270314584359732690501886755717392050865706679682677573425625619977190979610806213735871049142806108590922676144374515340567498588262)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33207904783999414309399,337644439144637868223602263186231661081,3723878398533908730527130325535,2911758290802637286683556647461,22717804197572706780649241734025767,542082212367860933705703555360329879630046731955574963245732305182986231510914108911727648346443691954730,61523703130825788023617528962703917248765006016740329687937635986502523113229682954596148195497185836,25962752089563983807211123655053871,22068687848796335998934887491473975,41657524977320113908159717963498964063937754141243,3961659608259324773984574607939,827662427258572401453511522205702636180037,42594189297145527381072347183256135,24527862362235705318472773994514637271016010810420973209609187049598095899952802796114,1045448462894594734982839929514999247802964,329669314529129430118844100839923421782,18256317950211226073081385088455256,12163081967999850467232312912955297017197726548513150997085,329669314529127012267078770800868201054,19310735824332138836455026089267808,1644360053834124851059899494347431228150369,305891440483350203073303138,2552298233192628668995632914133271781502032689288944633254197664400988577488825183904559001398752237796430656420882518635,16714210981492461002214066117612141,999813279286761791826310117152228161210990778504024688,914780033428878536263248119037070944768626,218009618434841479800169116966624727668,273044117617461474280152013256400337814876317486778005265233481400584289987066994138124918,26611551472501694331934218119287419,2674044785497858175912212894333,41216362196644038415060470910030462,1644360053834124834132871930343378427253375,24015571422417713554258430401974929,26936099741556029352577140663915156,180786690887057403723516010550748517093,24848619133974944060216655481310866688114090643288626299977064738199802602,271054824849681691761567360163225419759625592751824705937694996983992772152744560457519852,32453915510862602248077773164024558,25962752096817538833002882751959793,42837340469862738669863241236419319,43486615319706200879726026239841018,272546794558911051688033506907665882279926961204216749090016388914672250643782160584119039,274536087504550198256655035900253165640328785807406139959778244822244888631832294086251264,45434994447018386152554990564086530,138791064323,138792375044,138790802181,138792112902,41944676733798531495709248820712199,41944914447302065171209562179834632,139864937225,139863954187,139865789196,139867099917,42269195287456958222492404841288462,145238627087,145238758160,145239282449,269065531726183181142908955271225771094072668280399223525709769585439014010966727133860626,271054824671822327711530484263813054454474492883588614395471625493011651999016860635992852,44218049870799285927118155486925589,140937827095,140938351384,140939399961,42593713841115384949275560861864730,142012093211,142012289820,142013141789,42918232394773811676058716882440990,42918707850803954107855503203832607,143085310752,143087145761,143086883618,143085048611,143084983077,143085179686,143085572903,143086752552,143086818089,143087014698,143087080235,43242988661935772078342186262139692,144159052589,147385389871,147386438448,147386045233,147387093810,148457952051,148461097780,148461032245,275033410563100620848773542248987621175278142089967396134995337308156927975117127640257335,149531693880,149534315321,149532218170,150605435707,150605959996,279011996454378913986016600234162187896081791296346177874519049123302203951217394644521789,279011996632238278036053476133574553201232891164582269416742420614283324104945094466048830,42269848960903835281478738002481983,42594367514562262008261894023058240,43243404621879115461828206064210753,43567923175537542188611362084787010,159518069715737120298897820064782914371,115655492768076770837170861059892187972,44866631331544772338139712624661317,44136484395272087592125245222490950,159525209876696388606557190382930498375,44217990394058842542234905365320520,25963197756440607443559670334100297,26936753373896771997326899487871818,26936753365434291260024493385880395,2931520601028285667213412930380,37159692081219339868212979138925389,3169281252668908119266956415822,3169281252668872081673844429647,2852329912262680086762054226769,3723878398533908730527935632210,3723878398533872701730916668243,3723878398533908756916214698836,3723869935610413541557664486229,3723878398533908756920510714710,2674044787859293618926168249175,216680227991626147812073671582868935512,4753961791930654664802058638169,4753999269073784576075503768410,4516285764802221305012859179867,4516285765982939033117443494748,4516285765982939033116906623837,3307908780684068547398021354334,2753282622960706511864854680415,216680227991626147811965585191812043616,2733473164185317259833700914017,3723878398533908756920509666146,2931567749578026538715247285091,2931509719957967308410813944676,3248480404358026903089242706789,3248480404358026903088705835878,3327718239459457803827758502759,4575694797429831507103957062504,215350837716757361801984392577199215465,3288099321908733349558586053482,3288099321908679299764377228139,4753999269073820613670764811116,4753999269073820613670763238253,4575714142308998702819847902062,4753999269073820613668615754607,4892646137688395506226247963504,4120096588261364548656664417137,4892646137836059539611008308082,4714380351523042100809141457779,4734189810298395324043813131124,4833217761362263787724288037749,3684259480983130226464554357622,3169281252668908119269104423799,3307908780684086572791647114104,3307908780684086572792722690937,2674006099871630507778622296954,2931567749577900431328611144571,2931567749578026538715785073532,2931567749578026538715784156029,2931567748397308810611199841150,3248480404358026903089244672895,3248461060364195340917863093120,3248480403177309174984658391937,3248480404357900795702069695362,2931530272877618485211369182083,25962752096817538851015082238055300,30506011848043777960030395153748870,4549711394572603867728902718383357571207631752,26611551472501989515868194491077514,35374939035030261663501614721930125,3211666669366701461346791100682493295813825423,12163171757179683133445531437323056686694169370967317844880,4242450562759657111378152362174568001466306203283219846038,354244615838900883189965544579389297561,30506011848043778176203183173145498,38944771949623418457329287430149019,310727142518753657482908572,24015403025096113002293316307948446,10544766670267242386942714080437423178983288814222006817696,18323680558672156624123317213993022433477811567110844809880569156770530831773472057719519350723489,25513157721147634890832986995585722050992880147189117816738728,37484250257423127868046414793085865,265863855375867962913309200399693517738,372203474579307724337596985681841820588,3479275619725248328983523385117586881175983022,272040927094215050137441199,13660932229271117294843103143563180036227151830894595019191126106249747161504666457076,12163171762660447947238513916862617852124649401321390511094,673535961800726247608127612968869897965377047885517823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25730548781348569039255501184532527081216425427260719085494490886469528158816274567926582486992883662657167424679863948162988417140246854955367628703823280470829818159481384686952562896828200496006789571058289685377670157960974143961175579755749712894434459332313194125652315452294816524018034855292763393227362194892021911570516729521153805013611425091359188569409076405988364564573752209486799551554858817314374443557426735717176171959563435707883380929452077352959092562947256703772757297217075891278811522378863087710175786623125399347963485515894705344533223567067674503037514891688898231705797049244348383869432920764164963880212881964221425611734129808908995279464273658308580254570404324954118284904140499474793666686415636942948797701960723684778211212419116589052253985745885303019768333240438163331619565728316024294450724487400361230448893513788531049590230710623335409532615812170335993800908148206621053961335823756024548188156744638709486305854136151993148811334293610510247804655180992707517566595590790564964810776236229547283630130715673755739602501587868812088217171044321013830252917226137889242116602711263009436396921628706063738008247576060179213855918291482709951253427083475527764321230648770886596381102963023613181007367923756784358928691442992605666397246355133794749792573177729978810498961582779060577203933198020855963346134619853929869903001618326613247056320590136734654925817236361545010648414636049098157726029356059038279189869627635313105028911454083243066627714368521720596828791373265497417459612989718549676829615248249850972705881567808757606336240777623576412514769257626674087533143373088239567572330346443636462498167762898499876375797279274055548765791780163197307880789525019700944892508062049621132828142288001322429528208488855962777777888201301476041480222118047296433676842452036873186249709172038226897227477744851681520307554967300039354407256740078936383470069257682822336843467816033806398356468961418926877305711287055073004798788399199008332640828491399938523331568499403232785235318828329325147373113421224476851167989718622662512912521126439209349408225543608081372248510220285993445749732243750451261978939331420261528970408953117554235668267488665176021148670996774930030376811971025479669562475226558449722740218803193876028857074404600607818537075121269001546528498693518963922357741149687548392845165001934290274724496331799244484216950020603129522816383601024513950358124702602214634638712406157362640120127254792275237602374691827924328012918561501387647843470261311705231942920944237242462872572879704699444370168867985432825733099599850879990549976921954038128493404745896460210752536722948884298400849682018797002762377854194613318087264965515985198951915801042069469529033149808182728023659799838669033126873400439609459424854158556760231989718415161111859007565987535798837358995366832153003513242078946792740692743062134438795182694294437069832591831116660551402385668594411673051415806410125549447795350693105351384482661426902390747408268221361202818303069659430748798747135831788335909264983577173351249838678649172938536018483597772456794044193215978032154469135383688893683532646284109436820743762978442695293650611540631224019560802145662774764975878368429668256849559989682715178722757841695895812526931617069219222005874306825447008835297382771267249853740982713704750531423308246809729935448406722665790076481405674858920435778288926134635254726158038894881350509311161098945733756025809617886165510680731622760007737087261828950834159877954584846323319877270378186840085461469948448779847801062276748836823390898180124938286050234375727543974335966320655710280313948428646027567817111542773506905223556630208210017501500140706093857411724514897827436683014047556)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944762012251852933385782236812295,329669314529127008725412001644814013448,212690516020836410021178806148493481069,212690516020761455292052988652118086766,353584951541336113086410922290035364985,38944762012252443301271329315493164,13782475041256633028949460893763196316850038714430972825481673901242400057168081556803,18290419860118610938526530420883418131187733755365449331119298497301472713662319844094378437088580,119868682449784457651290904827248385369930044023615356802614184881634260748735577594107206,1937304864022783765156811261900865477808467485381319824711,3961659608259324773984574412111,2236777411947284744155678370848757621274146919813290924810661534986728841700070073319800542544,106066052055253374378616006709090222466923001871917217854330327,2285666275379312410226121067370582697139382161261273394825928905771233992894390154268202079720,1393946129934645340653609421712792883041770,8378056120748947863670053582944423898611516672019261433973344504379498933712150767235254060160491,253903155390880393487528392235268412908,1154338820309354534539410695664167067325949,38944762046103104012139907586725374,1034919720161333361952821237919564081347747183442981189270700284625251312474930164773228221951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17154312144343127438645150975094384466372243483474519143306282931335389928195131612974004116630836178792702579127585673979175029645477001539066407152256000070544146267723028493476936643113562577637948384962582227148677316238199354831535866076239876087947091981324610101708377602570829996262325294642633948421312369943589316799857156379931410121867812361245094210345424620181991275561368815062304706427770108759103292335391555361664188025484437192316965201925128115090231095399564747589246417498840049468254699887592523950898857478767881289771344637507709017976185580133901609693877342127488837893814422738251302954182826268147736050688778758355156442963243398511713183323600878769639037665348074050805096126632611076562659195665731805944241284972047253304797056314979629645113212554934470936312258528979744982577222133658200358734181282797874927619784429390027837432908100301406410021563272034980593573367782483386310046469204308957023327253335660805493518952740667199681763485812431473441880180890925137679317530067638767468567394818104376291575640265431111772993723613084689866363730887185671198059276232166116653970885430617530850585412738411040985537598191244614404495446819022427445459796430877755002820181767711415956029397662955063576661659690722712475651391996894822085519814079829281683399721553894822995069831761143084676349448712051615103290418553567833410474966658882411831614759275997038984030617996724156535977035574638594339239070189973954634435832243533389634063467123611540145278893945177356651584952271601225289031272498942389998041127686183903329794117740547621118173925189844959048482939807390903320639994992727672550737716646896757433328712203047714852483130353160431726505626452789938089632083488139088497010015306879819647842664369142458757706455559789835126374676435433699580821004194386579298076055910011561896880860999816311486226438005432485556351353425656736289758047319664113302103016610785632990309863886419034030566386622078770841979244953650477791250955178677406904771455325007322017774236643363510060251430829083974543333044159166020635385030379192152190501477000216257559932657910895233137003372591674959344220015303530047890144586713208051037760985101000389499725209634441139500049063372033759810839123913365511025571808204092978799309315027893736050486836258620116085149833451990702705760303197903712860659852770965632826044356001230098373258956986467732452244466575874084449967556028889537240187649878130291475578113144443747490708431772874876377837562851304172230861622259058529395558181117761388079386162749451270442363117038543206514214135451019892929328919449526379743689223707555672317303045084519279238478540028708034769465640345335429931327774274691428290491057432478665807120101736625223552761969909586961618779843838711158643270795279028904553701144704679895144440949481758159123648988324001449622700870148323409939368)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26611383109028836191610010159289930,10074067308468608385948242035670565306552482711148968892616797507708376576279965951441039646461614556750911051,26286993318060046824709804441835084,34888101768912445249923409650325069,265862475865002155865607695309296113230,82525731887912014741936996229877542876000848036326220746339142329207666373883804498251230338970162592524766647887,3288099320875715681430851163728,27748545081548683731161803732522580,18323680561656096042582037066925315922358859210350006339027013305656633255270066163179844140111451,30506011840789780518643240049317470,26449272401930183902095359579625056,337644682622678750243096641806947718753,2931567750906282192812317611621,3248480404210543035688134415974,180786690857339584945564070951157765735,22068687851214777970012093631698536,329669314529127008725411999445253887594,3248480404358008888690196354702,1034939117892732814148443065714705420371019823495931332486367821841732275198184295722727347882,4128785826182962016170772853469052305638056807346706646446805304458236621625167158654308706841259210262550187,354245183993966258135752028319805183661,26449272401930184010181749831210671,79197345456,2765985240045132897769147393483157471631027,3836087548218650282393803440915119821295818421,25962128096455789640779783964759735,285803329829580036330057194135986017977,36997502145959058812132676432303802,24015403000916416018380015402784444,25962752096817538851017280993007295,200727545634048443732645679314963470018,181245383063859461870383145730450198027520330602181,42090544034732784305110724668915013755953904115015223746620183381191467247426270901090984363219693512363480291016,3169205089899388377286107469516,2901971893925831704530549098773975979366093,42090544034732784305110724668915013755953904115015223746620183381556842656758996630641905571398800296074482390734,3723877189608053087101741962960,24016086405474498940258565040117458,1034939117892732814148443065714705420371019823495931332486367821841746782898567689807731988179,24015403015424706445376282910922454,5138005863614841834119961507435914765131091810914944305007346604193950519623008490235336120725079844884420311,1287202962679106736687261877917840783126101621098419928,212690516020836410021160769758677702364,627197981398296122329096863700673189102916480824578162232342114769769350539918028593180642766252889183968,24015571422416532836517127920326372,30506011848043777401511467148941030,30506011848043778176200975827375847,24014927625896258540359344638301929,25962742186043669632272908510729962,353584951561122601090581810463697344236,25962752089563983933305310782461677,350936555684355638941192705867319154417,24015403004542750683297541253535475,354245183993957794326849152608494524149,24502874167286566609022247913330423,24014897915335315691232747059418873,25962752096817538760938691644266235,212690516010925636152086164764332398332,351586159847331051444157930458828609277,30506011840789780536655427723368191,186104251976621769614199040996070921985,41468604950067456087815,24015403004542750683273349849847564,389918524232743896278292338866745365989280669173353955801663514137934751176465,3194212550514637998311771109730559007346894758819598117077123995125786108493928214,22068687851210498055109441380161306,30506001937269170889537466087020315,40242836246231619959596413208762145,30506011840789780536695022758958885,24014927624687332720740317417150247,24015571418791378817263514471896872,110356576607101798486824804139141376371162039457579,3169272790188170816862733473582,329669314529127012267511116365095769905,1595459957349382108992000183049648198050710214917855027,329669071140206931710737561194981758778,265865153450081387399248813215248291650,34888101777375073651259213396514627,265862475835275876673440246468148991813,26611551471292030678585444024489798,212690516010925636151978058582066206537,354244615838900884223001227105633670986,25962762000337853134059480454010705,35537218121317955232211248051066707,30506011848043777960030401059362646,42269383506330724808859309045880665,30506011848043777960023795399169882,42269383506330724898931301593290587,136649414492,200727545010051708318298544116743771997,27422946905149826026989546490664798,21905774902143333542426947486848863,21905774882800077508576728058009440,23853123972658047252902510973785953,21905457970150020451226353882208098,203381133114390030497484927101755823972,25963197755239945819331059543709541,3169281252668745956693143197542,25963197755239945819309065552828263,42090544034732784305110724668915013755953904115015223746620183381556842656758996630641905571398764267277463426920,42090544034732784305110724668915013755953904115015223746620183381556842656758996630641899526031796431183207831401,42090544034732784305110724668915013755953904115015223746620183377537177887206276955426728261541285994498327943018,25962752096817538851015081432749931,3723877189607836879129082042220,30994037522091017821621812698257261,5199430377267353556949168985966,5387754442782237254898101229423,5476883707463961467058070394736,5318272621038750063339484911473,24015403025097441167866622859057013,24015571384942783979584009139951478,26611719832346299201820073306658679,14117468280552814810171017594804088,265863855375866753692341680591165986681,19472222495993072064118043697125242,19473292221276414624823875779172219,30506011848043777959997407119579004,1742442458415038590910637794005344580048765,41657524977319446616675792362226858838780171884414,542082212367856858638375964621521252532004339619187535341078835690437980890075501045957115809093101131647,364510647860683665497886231650997342710743542155920396902268334187624279615458797582184373561976775334549889398970240,14274088619335996136739946431877354068587583361,1256558323731131012055651160101221664463020947175537279418382055860930954882938030172460756911257248962435,13731926382360396385415947527518626607452636124319827105668,55635704398676391729030,3169280052007283877461758482313,14274088619337862673033919497624092194050938762,3114399134420688803989714058994491590768832532048722892683,311059148824479106846003789539679278988,26611363294734209913816903898601359,43242939167307185580800907216590737,3169280043742926342063968491411,24989711405600417246976269611571094,388070205934956382462777241,30506011840789337598651277476894620,26611551490636024402067829469484960,25962752021863399894898354881599393,24015571384942783979584009139689378,4753995644657599039016400852900,180786690887057399443330880924664698789,25962752089563983933311912147687334,37159692092101738279995128829876135,4714380351523042100796253968296,39593719901079664444592429204674474,2177945402042579981707936028535229224818604,279011996632238278036053481069887284328580594809606046391225961260514198562196521658455982,36997413005813306931700094663301039,4516285765540217175348414257077,212690516010925636151815924593944467382,24015403004543193477223899436586937,343610791872621557239770770623390914490,137397746360513290502439316204223499218227381802939,116933333969616434252208668891460359412122296522684,23853123972658047252902511779092413,2341268975356205881830385299460412090521534,329668097535028352202810854116779628480,12176773166748799644962375064497673980281460675,4516285765835365080527230212037,395289557171661395518199576616060797876532798450488566475621293185903486063884167940480833846810023742989420382492615,30506011848043777960028193713592264,329669071140206931710863664183571388361,25962742186043669650285107191519178,1595404420867097256681728889255074673556724579534215118,25962752021863252519119547878774736,354247699230681711719838945666519898065,22149460978615287249293143823652819,117293535295683707425618002597225946623524535900119,344805736732530969027467056487751792688774382510204712932312542261713655044169705715455081271949086008792224167466968,25962742118342052648240021454493658,116933333969617100732574493059120497116948065425371,42090544034732784305110724669279286424324943273227092994779235632707794341884362563147882381962244827895461681116,26611551472500808888218682208196574,4642603437585260084610455240817175688272209061705765966805281386713336078809431759910873919874453886048770015,38944762012252443229207136328718307,1481023850745009956058883831352976476477412,1666142772828292549905123092986169907058661,246188663029192359653798247755884377754602785211957320065671798139334797302117891680868326,30506001937269170889530869017253863,24989711411647997950219589423765482,40288013329350044784619,38944762012252443229196140943808492,30506011848043777653779020200581102,44715231907040337172463,3733735970368301969457898133489,38944762012251705233330202360158194,38944762012252443265240331392653299,999833005276894003836501435679252957587954587209406452,30506011848043777960028189687060469,290171713678017475651082230,904041075565377921906117698301859367216473538402981879,42090544034732784305110724668915013755953904115015223746620183380460716428760819441989141946861588031332532983802,11330145295695090796410666288185233365271648251,43161977915334437496500294198073340,625060249416385861718743039]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2269405891694452484659790742187360419519734533365021339079372998078483150226895470466054466574146819915871506404947166485523204556566035935231644515275271420687151544158231243584148219859849623101915448943872255249545775882010846435719422703418927391930339313231537933493956397449415513630790787662593377541425816584906953407539954585893022941214293693579119200466119656825532957794435631088575778883685838951197810054554859602660102154040582093361152839911290061814470182654452885519899113383673486228210193458438065724034089323322995849936341307905076891774373532184641734494556770117516123546523369769069108664513832810871742779094670030240644028774041147130368787661738548449173141435300920772496472904322147541234466021857575604405707218426176456287401936656832740110192303313675700722419795655154516588926242122962363316444497348976519250997006063687523116148785539074612293385592878785846265515525830833791036185045320728819867499191859262688680103310660814987997933608275870612156126767813724373580956669130381769066603304334228738975171516328892384733591479955558835813546344551764974625013262793936251587773123202312429841745638102820226164904730523911347168560702468676163884440115219677799540280097775811641429107857946331800657913776312094486178113623433885841276302070331643397562391993627932728245828786496277164749215132505896359995836094612970130823172115920516388720252807244425422548070587681332737473177792333603843348180340108738053450829797705864873234482203740218189950892739739642002953915542728781972857226406149001738958296773882346137573625017597520818940080035666448136857284297413963349642500066794580750124615892270707790722016442360104852492266151334662964024150177272388994029906594059029695722645618244049193145364707085462929546706215058184134003630254886007681249499910454233977657830142136646422571567083349655653679660594834619426059162978953725023129941682523406926445607588572952134863962020589810671621643592153037149230659248380193837437218037825222725740326277441050720135987127656217997534908902845093433684551867579368725552013661469551812287281994350344361929736336405651685493960897341358625175106676606551454686678166617751840382268837418904353895432661718589280690712223947822483383749747691805256136876141649329636681969759308875413239251333976941150842628738108482238000619195324806331107004028482885905076573736179320982016227260339102790469116917694481234458754067373070824566405032122630115740814210029750462506602523816282793258479156647567938526357729296000277967519526785302117184533093628691282784062901130634969690726950849784675395218633679705788216049339417917884866370231397946122311118995659328849376604495782284373037197757079554959382822615141194029427543272594551091509889821157133667532713877600937790163490338050610704962907588152901350709538092871600332333904845345363424910537054413670489516039098925464369992309834052200296726746766999058936340106223170113841068752599974421068986168055092789590943144413799043132387148801360950443427286980437086439655360608683283273489260837110281535111411747280412237529600505229778519459121721426884750766987583937772452882624257101635142420625992766361065253191502219095434477518386715095801088813088303021127567493847134072852158674372290075454712547000007828715975708487846532848201513927006544651246209596197634942524663269847950732215108636297323229980162921664402509391181231711528125375524326104798399058518912888470849235206103868142416280057738452549045355520666344337220180193815039647794138710978908911491533463623582574134480180233078430619457927808892825539831324188913507964774644012444721403726597179722506665448992519780234410673387743185610568755195216900175233895956436530168823685362825606913338308850396471636928892374354575306131548233144623508451410685957209470536125025741660547041974029941)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [45600675622578395650048,37970849813664483375029323817424898,4753999269073784573876480514051,2232717268080885121616870284900019343211020036450149748937076869628290487807040687381336397828,48253119771931322695092721754890234115787695123350655087356114890492340606590376813976859735870683939450480859150,204715715834702797636837746145348458514,555406625929409567760572181243700776638484,47371563053654512605205,1742442458415276322546730273846432054679579,253903155390880393487114028083395926046,6154885262410789754812506545413178521960051613177848862753,19554471368832030211571950102779940,904041075565377921905630841241999991822377204750489637,388071239078751689385285681,204715715884220399208198896354941769780,5890273409659585289942733742168307117872726328968206537124435168871198118006488458128955424792009424456751165,253903155390880393487114028084201232448,167500091311284057983052200723436312644,353584464723875827563219733036420634694,2703769857682865580741826779209,8438462922218652144573797151905871,3169281252668854067275066939473,3248457433439234608620227500114,4753999269073694484289868011604,4753999269073784573876213422165,25962752089563983933305315077920854,48253119771931322695092721754890234115787695123350655087356114890857359138657735344296974369351005582655051896919,153388467252335328620074604504543660212771111715757839916239739464218258458563441151738099424653580378,13203522181380874157370691610346478247218813019,4549891071638355204385110300131858758770989149,380175675588462988768275641928414807704264011692480607,110356576607101797107680383093341082296983585298528,957920064176400335405481564922562188691585974896367713,1034939117892732814148443065714705420371019823495931332486367821841746782898567689807731988578,5278679097571677947133996210276,1747809876437242430098969665973495267432549,181448059778641439907432735099429427302,4415972265571236923769334239126186433024464999,25962742186043669632255315518953578,220665883629064880959728941110247463020,26611719850481367213785215750379629,13731926382360396385415947527508707368446312877937839839347,2535573241235889011043306936437,980554908393378670689491458168,329669071140206931710287196826682005625,194748884720298308927348689736665649560902680287354,25962742186043669560208717403035771,1747759363501921314341154154637757568358525,11285505693007184423805394908505548809824835710,388070943804739122054142080,4922355490000410756402681747585,1113216574643592854564607146253172397433246777077432710404086204068296086798112134697429362572889398810761,16054222863446891117031694498122890129436387568518573766024246889799955774336341007289886508685456,8032388858218151860399957738625170,1229683301236842745098505635892327891834591753121019568053024107400937143360429365438582808816800864770195,11419293812695958807772810829384171085278648471,227315350190570389196951915093632981145,1069699889406013868998261840028,1486409877147907927196495103754901710280862,4753995642296361760984998615200,336186547877069676699781016465845377168913189544790396473698975712106901228323487905701618811119867699349895533140140,13045727517036986792203046685924415822942896730077643479213,3836114778784994564571212357823830638083545262,30173743813983467881833224072278407624951002437521903169920873564316346085690147182767,26611719828719521742976185782540464,30902244638616129186900968583589587259151240618345705300746975660005574417016401533106,24015393153007870083274670648596660,14318020388172696730525442357800960131483146426,26611551471291883068604057329113275,3288099321908715335158465960125,12947516120026046677077149256520357755266402762425876420798,21905626349338176376777806958401727,1742442458415266419026415990804232861685988,69453588510943373013032568486759141124275555953978499838307929868455813557672271146002909678570412280,25962742186043669524162322023094522,10073941880848601237255419720872436073391413370807562451191439781479586326542726832525443391391135943218010367,220665883638958728981813157163832842497,3307908780684068553995091122436,3248459852176353591022632311046,159525210124318249928573527304909101320,272548373140456527141234326905146242565763459207814035674474088019720035909751442436626699,4753999269073784576075235334412,24015403004543045903271312713062669,196734181383506071096749467152341539086,14987908427791193491983169240438849715256563984,38944454995868555241400827590482194,159516446855584661340452128839583308051,25513157709174282682218376104739414928141933905928956340705561,196739780002063761798353350045605304603,24015571418791378817272311907096860,4575714142751846661379248822557,22068687851214777970012095779477791,14274088619337862504674074154776337211437390118,30506001937267399984085400833792297,504002176047724855489596295589483924028083106365564776176857742699938673511968459157584999215779394197802,249905249059174629048569045480667126059,8478221260242591014895220165042789474365859043011081957671479040178555649196183524689961224870203,4549891071639085450359005602841166739734108476,555406624712464991541471901739480915220799,1017796326450663813898155357799849828476367701811501378,26936753373896624423361110571653444,27098319412768532356438579984406854,26936753373896624423361109497649480,26936753373896624423361113792878922,30506001937267399713873821238073679,3308016377443467717804030368080,27831090332217220800154061156216927446562074467519600195743632154438343001,22068687848796336359231651895089498,14274088619337862504664399796668290998189955422,40242836246230291163457577316522427,1867721901118043498937664611425852247523488718805672930165792536041129484386146762,15300377813959012343297348496800581611712419584456072806217074246051804828129151785431,1043087760578427452881236475549900661408695205216622400445555989997396558011530587743574923757,310328530207041216584914427281364306931614920041054746230847982637132759636928859063461063045746615416092655211354623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2048470401363262149557171399138526194880834612105990733819759939735819257861341128922516801684583473046957841424400372858597604020678578026426207649330344306785277196889760412070125112945361602723557888143569107792225162123536406142169756177003420822423356931051057762585753747359683991324940117937280554311691500533050994279503881531871091110000168815626422584914270174028332163897077003232877687146523501974191776668187100153082414374481857935595434596822549232959984100850791065976372126949407087078134827346013532841540059284359482684181842581341067876014493697875016312539582118387403945765623693880809971586311888785716235938241366851494657614349156358385200780709337100403235153651570989831013314809564770853672877022248491605528842058914606612705090622132368223408968804252248267900232952468384717739914704406303270597270694373930200355899429584449245716440997226267806347287343706943448699588362887478891659626177905215784259153244204758920391020549416695777956151681440845757181866937752430021328906761932210812240466332762768280338363942210379336747587339854391270279322704995899845092886904397399951264874403322283514889588759118541604338927571229442012897104080649519707867030748364807491546282714298196244166545040923631445585516847262715537825586755593434379193277166839204208512709684060510638573604894510877259436211129918443979712563313128580174199193367759851969683724224549710413676228706459743135254646690072191964805800318260487305500233577048268126725721493473511823427168050938191089579924513307597313515320326872769880360490823957360597142464480432415963158874338930338503913053703511895671696516269351503443939713327704706745906200826956305818808993117688630161168600678968687429721749077212583485974498625146837228847478825231675600364294425460113264174188652747015600087719970036254707473616646021438300612761128649999717290793092109184776216607871820234729198884841300276277460556272070933872036521048496740784318167738523358119601156621242521126932268771350605376206567996567861258650305994563365820490229952606028961556053124770439480733431481300252431665101118634016897750741124664464334169958316104045698735950912219856581073061705921621738599375141366022355194532644880197486775357464497917468937203355496840559845822005170995128991251745178331130574835440441851523836550849736886947859964278253729620267627531991405027994818934599109904543924486992506526237603064906008043651904762562181179768487005059321981715006909860720532731643974368198432273328936637104363711324828000354030105420079456709079562136658448241214667549470317269620770702690508902905029623456329812995376939068081984767893005579177243715231341398524374834149856981871411062418545705861440429179590212242214246634231242453785565734392893674817926309392407341108058416219509762517647400909312742456753814356980461181605167952189821545425684938694809058481006564512680769850868797688267277927911295161818854501055786619875993848890342209376153960369528500040087535123929817873522803095323217750116053565478628223795368899113585176177700113292080395371095472471526155092285070469614925856077887418894414291949065781090751554329345809802867461943812554391471308293836613881079188167557046971704150517816616702226188616909459151215200931790941371650037050541999053438804950592560978608196029393144942847763261257838462374195101997069265388732090514787798993)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [42090544034732784305110724668915013755953904115015223746620183381556842656751685552126721789380348668830386592450,116933601937926906882782451130246118097861403417476,26611551472500956498200073198607239,67111500953057006410939722311135048254498626959548099154633526282521566068086751344062008666574353985868414569025656507307705788955513336241037074602890,1034939616672985752487188203813888064298975877325791863807959619666074078545155800029215169419,1383005125890874026729080467310815207747940216016903055,1328608593064991692509823165238138918017942,26611551472499923282298785941789592,10294451469950265969994867849933867846408294397691487526068554205033695671142548444165716960368293147073158041,1256558323731159536030361125468477444648186050208658528674293734397368759882787478818264539968325101394842,180786690857339584503274565343962733467,2177973983284185192088931761632634967268252,80118145535006691931097194492127958903220955946938739093112638788587063282793165277160854177528943565037172267941,30506001937267399659755852475964326,168166895938199379711508146237491518378,204715715884220399208252957143729347500,1113214660231780066554684819512097010848400738385640958440694431935686080127257178313888380398942245985209,568963797081648111722701959240017746786235177994587835147603476605104746294967533249311721356942314150852,84329412591482318861204901945797073937558657187283321151045899745746659848774503959604062670507589287155532405704,4660951425692861331232374450094225381672838578131663545544141495552697811078997993780031789454151671257078729,4660951425692861331232374450094225381672838578131663545529167679992157154487815158618225801037907671189134282,4660951425692861331232374450094225381672838578131663545544141495552697811078997993780032084764206231088896971,568963797081648111722701959240017746786235177994587835149431334906335182016449531890512525206338712738764,4660951425692861331232374450094225381672838578131663545544141495552697805761842582107416443202823378824174541,69453588510943373013025141508791228855741598876292460345166440009953689857423848086850129655538752462,568963797081648111722701959240017746786235177994587835149431334906335181773090332043781329561855004351439,69453588510943373013025141508791228855741598876292460345389567249308493868781813555306274962024799184,4660951425692861331232374450094225381672838578131663545544141495552697809085156000102658275246361656036531153,568963797081648111722701959240017746786235177994587835149431334906335182016449531890512687355719191731154,568963797081648111722701959240017746786235177994587835149431334906335181123983889202329446803435967060947,4660951425692861331232374450094225381672838578131663545544141495552697811078754565244660754977220259905379284,4660951425692861331232374450094225381672838578131663545529167679992140820934202953571978230855148842208304085,4660951425692861331232374450094225381672838578131663545544141495552741373204138892042793678072506202659593174,42090544034732784305110724668915013755953904115015223746620198351353229109599426602410704291305657088580488633303,568963797081648111722701959240017746786235177994587835149431334906340499658599417285169127806897374731224,716787771085408290751394554923410960227782300713964143628341678748428670353067538885514009954963112958937,4660951425692861331232374450094225381672838578131663545529167679992157153823201160723348684745172778324433882,69453588510943373013025141508791228855741598876292460345166440015271575396224486563497817581216177115,371894615992552173485908900639624480384951868285477304193964122202699426443292152904098615267040162177068380601818076,69453588510943373013025141508791228855741598876292460345166440015271575396224486563497802187784952797,3046560694210987405196565714039803743313525704994630075956954089354298770418523743904689125946692757061068664924377553886,40888090232352581692431310603358873209698130465346850573845384630993917643991985196344128723863921802651975654367,4660951425692861331232374450094225381672838578131663545544141495552697811078997993780030461252549566345092064,24957425206976408823370266329414072265224402575316009582239367899990415527268546242414714794421949244092343281542091941977057,5871925420731664717835424193932582586186006092358842428209223323036451271933300675262779352829217236775443426,716787771085408290751394554923410960227782300713964143628341901875662707271441051335152489960715986246627,394058244478024068042815856612931309945124961555280995712122531531281275450798899398640086419674038936134787300170724,4660951425692861331232374450094225381672838578131663545541148340199444121902516847242628841829896321409063909,568963797081648111722701959240017746786235177994587835149065959497002456286918422559108020852108843654118,44045416305794837118106820574853236855880452461306700252210621752478867701079140837183385596478932636004012929060014592728039,568963797081648111722701959240017746786235177994587835148335208678337004827826483663064162384480070376424,4660951425692861331232374450094225381672838578131663545544141495552697811078916864141617182772455882251934697,5871925420731664717835424193932582586185992607448794264603376860165428897967645092543614122130266674432154602,5871925420731664717835424193932582586185992607448794264603376860165428903286179708076531632072060527219678187,200727545010089185166370624409654500332,30506011840789484884316310222445550,5138005863614841834119961507435914765131091810914944305007346604193950519623008490241381487728944736158981104,312791456391266514116768826411910329150293702832618002954721120962640187668214553676408928527914414510941670549330933,394065459237588085364048649725963196910422599211454896534041720916076611821234267188749798681943940087906047325707263]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1939101091536327233857693587844394805355874202954838131780043133507455356761295705592231512842319245416012781905065357450463111825858203020554593199388800428080984766754549032941226358815107278153655420992217981500444605616844056879796324530113898168766545668897935400031231326131052613919820875964642999915268744823021803369708357180692689311111852160408691128016614150594366031732599775281209877472727057228655825441679270999158076175578259629056399659128310594458642670569043207492731097615201575311286555270427157832222606736337345669176276351043883723103037957401599973664112414944162379665075637173952374444454808295925180252805915088696835380195031560778952084351716159703029840216291170451140147736841526874091093940976466373015855970297535039780523917015887272246489253875283864746422604700587627928565392539521065195037101383547611031237310265079798500172962980355513379806861447228652903060262768614914742438674502454043629727059929770194502743167901983418982809097128121066826243945851760079867829273550316993265273962456282853407892122406109685593745302639226051194728082062063541646743861293432112434436501365539230057518634090310926274614898653174279356944871039897291804413400205546148210466881096441536995396379530436349876786852442543233756640183290237788535059672813125213981533843630095778929795368702272923122035959940340999372526829537744624427306776942939094979615512435164457243095509228887312605378934755318644175374536136792425587905905313993207495100056123877013480068419664716648737563415938821010561373131432429224610986693241460743545312185797772723285722106750930708006220956485838846925909524762116673189601137946808549061362149635357782014119467689414313673709310934293753365380219561782753941832630935344782224323507174567417918179501401987110200990028384513668915679569971351284097813259399335084841620764467610858287841666048421314665047648621656218279212295456669815673870927085629726463369774458162620667169794346565959020512974694612418483738292041051234909466572432428424168029770334695009975598761535298538545380926381406822326403758698294817742401487986105788569102993569844759870745525391139859749140562716346639031438726004597995812326557877013385763472409300989056508659369805687751860611061786504208679207220406026532630393991366348017185921976437032783810896224861224135038302102389973157692904594070341993035227191293988443973086797738742734305531916943171009446714727780096045554552259374946816649513704619399844493620195453552357630166847363201714008087457615707279357452329394815275938719918201461546224545380050721037803742535685421683846479577319355764636416863288585670287199865422818683182232793355792638117191890496579344642153041650265394613723153317437180876492002050331121476287658888188211309146775904794679693602614756193341917235089944731116774833803986966826037336222379098436902139867249613496911316277789531246609012585452799501676704101657155520387737959875733348853822023886918526477531635683986492886648209720118121332940)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1227449572301947650758491394895730574766343767441865040903895068693698227109863892166466181774155974810662,8478221253777267495146594739639997684182783105366157644466284551780407570540352066098975639444519,8478221260740521350193210153712361392425551709543255765210715320935753070728648520920778487733290,8478221253777267213504045594334888196042182154666560696320442245204647588248247926158646050921654,38944762031595994302880543442181303,220665883797433188340466011341791075512,568963797081648111722701959240017746786235177994587835149065959497002456286918422559108183001489322646715,171958756179495750593039133700464257826962133676140382637634084121061950445710094655705098940195735516960084078085465637757492413,1595382863628683746732840535666752228087485845148376254,980516218044207988565208046783,9321347339181299708061551934579945569956455533494308861087888172511212370306218592696996626002563403700346054,4991221952191477257376868970136581202355728816570660470440110428364997477034245237567638406245432360997854408,506643178420609789378596670627011254870746479997748722627869940781504414620873,60127351070435823495403792425399021087519429710354741360921602817608822535897995273511773388248697283589429107920,609280023460873688644637325456125635053189552804035701958021292525024106083281889351518450229166710299857,40242806535669791468534312994348242,203386568948766180408340216904882953427,4991221952191477257376868970136581202355728816570660470440110428365008368728442718980179378082517247221406932,67798660243220823129543466655934422229,609280023460873688644637325456125635053189552804035701958021292525024106083281889351518360152776116378838,5159836853800137316764074810583,492563259969010266074347867550361539704482178353493274746533671464539763755470259716278776283395091923741483890482392,492563259969010266074347867550361539667425994816181177126170510327237554155259481215830759292787141428080221133839577,492563259969010266074347867550361539704482178353520241275219051389158599390434009576354433358761095030542040895167706,334955235183432349224397296462715889333847084772121399900941390882129454351268248750174625393009313154387796132207835,334955235183432349224397296462715889333847084772121399900941390882128357689729807010281920607750434875467397907717340,60127351070435823495399718353567865264652706237442024551383734484344311144302953323058554554016568793716148509917,334955235183432349224397296462715889333847084772121399900941390882129088975858916024445074477847091419336929148247262,492563259969041623048118507342687064953521824187419749838022068895666737457432977749870224934040300750539703078460639,4991221952191477257376868970136581202355728816570660470440110428588124712401365380413101650862295141924838624,3723877189607818858133502336226,69453588510943373013025141508791228855741598876292460345166440015271575416036363633212108048835910883,5659071313056726954894351014891372217860121694830062019743632755087960601038399242077582782409017700969249805459022519524,41038396957650107019016237361553390767689598333104296444543331996106799466348082019738967140029280709624866118885,48102813046633797368507794996695716546035761908603637171889957462314608819677600024218342026302232830863334284518,61523703130825788023632360301450674319834363570015229274604500652609100642802865499682768139644411112,14274121330313343125339654678985121838117854441,291109219538546921698078647991052547886872901878820681836621628851130068321643697956749267967451313489832999654187293331622567147,1676260544721728074391595157166590254883226663133912300,371662855671451453318552525198740392052352186564479485319432072990793598647981160018268332612411080995937944524408984942636276973,5376637732640971327893898995953764264633844294593103058131179413144393029916887292890275187964841425222239637719987887342,656327848222774820299548217279512239431528708196855199286394658960508257174638495890263681708244354342647855719750895,1592405421648405368327849680818911809573156627112074480,8192321893683716602897915321183477570129226923772961322587100376284370857920746013679444417281892827757392191522443711819496997205547819845699083505,69453588510943374591651141197948200595941841623853301119333927055409566395254607048875624206243568882,460479328611733452864530907856414559837367066078978674513207979392756814552307,4660951425692861331232374450094225381672838578131663545529167679992113596350682736550890130315704698381901047,343611360027686931152521571837562428665,40888090232352581692431310603358873209698130465346850573845384629166148556623402835015267879858536862247985192188,10293725788005859167945335985866394641896926985053259258698718279357367724004373916208016397259615381221383436,24989711411647998040291584386440462,18324071684998515379229169013274583657380836276720854001379086333271313782478186054300269128293649,2528945550554058747860861660105381618191436252084970743768216325942120949419205717515619888909119424934177425566205307405753951296787,4660951429520617020328435580555711151690050630342859815748511734998570780022110720065876435532703213251829012,48253119771931322695092721754890234115787695123350655087356114890857359138657735587725514575498591300402995633434,8478221253777267213504045594334866803679394394078669475728333173518355217877830172831382612581711,10714344916158707364826679188072374530224560889768582480598116932055162544393723442991445389188436,30506011848043778158188784126795093,10714344916158707364826679188139779337624419907747672897830189459295101556862226419385984786472313,311059148824479106846003862107446713722,1377623212093755644252754270853579935325564,568963797081648111722701959240017746786235177994587835149431334906335182016449531888889175699054447926653,10714344916158707364826679188072374530224560889768582480598116932055241796735344647653353890880905,10714344916158707364826679188072374530224560889768582480598120256910122918227631036647159476886952,48253156474634975049120713206066163788940959797162164001714097625598555901764388573500074355148805643375701237240,4407706294524601854759902347136621712148491778296709250517862734546143970240434821386771880267320273625127245629667441615962352342420496615174433716538586537471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 107567887807739070540067660514369763048975675535821263213477855827067810881325877298150386283420846427266741680645035885275220229443108608512533032221920287822817155124777282040578019455564759385377270419481519242754995432102612249967264501731731446947887692118146403657522201693188029949370734797426482281556407814887190815926667134525834247859159462605887394200450585397465908026286221878901215174309357741209056917095947547738061776455292132270045040756100443728799945568114740140466167845312500461038350919844013643931221501643802339487688242235725136025611025681309703200336689682398235837074549575314870532318596653398429802905800325056854006935900635697553689161053543200379240497225693033053976651409260535939888495916495858776796553106782734719057750386767514760302219685694842884950021497502681565748234946802142905977942006981316598046499639830405466619375333018796153620843241760388042025344764244295281004244106106752189252747412960940257229275662129728966523953954062569727444019113463976953874086459000100463781837430338588889778049390579930896847530164505934218988576490981813431303485029467408958248784499803426184545134378269798304296844394342729772853779156127324762487995051692937813884227781407902585970681885803093324577140471285715147968808024717724800165723021291346564703265607056458502564048841154599497340524434129113173939720441587028292755596598575595656469013501186128997358017706880427409561320152272070267745836760193164990028707238440962693215917672114036406521277970092821935904671470928023909747897368817549489500398503578672317856721154017130539896147134397518327276361902392419208742335066259390160877126931691897201972937039651532011941320827880101452495260237761045697170683022144636080555196967653100216544830760219016658039723078230868263428980792863848493740153065580491451766780360194884828761852668132716277992272950786099563702138407688396845709901284983286666147292749155596640967839600183959098119992557505526439387669747185992398896362183105497904043629946619472776408110626838625484246826272292034898708174590712379065728797792478104945622807617044010249005589064723977956027630864291330653191154996269919283758992070807608645025493478992875149827012315310859917187902420912246299584797784862579009943238060093277401526102338536242251544852750684343926260173887363230286212840246376098050776725311180852793919100525675053324440291435654535492372244945313375331234223105917783591441642973386591841352234385888319794989840832612089350066678131615850475086466945602639277019200269059444910865448411727804768090827482079827293062433914896108735204899172230361563667686910737038330280867045610410491907022858349474856150904578293921092874455562585969100851931115105104850023784854435691288642709058611693276431217291385687557544398679702637940750824539927952676379339834458000768784383447950245615367543969494940372013050882172635549268638778717458867082132218888140702773162775584932390457400751227232186288688644329510302169295054619570278815767152433818210065161921699796917809994540208129596850128636836067510059380)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8578357880238647214931389044550877018273081133706977668247845404989911992145226959884326342336120,1307903432148279707620444236825241031521552842989328916088637320807514959032436943724541484665,69453588510943373013025141508791228855741598876292460345166440015271575396224485235170077300658118269,1110982845708758872300775971890594362835951678826126213307022369778970234298009279529428159509669909470846,4660951425692861331232374450094225381672838578131663545544141495552697811078916864141615854444730998077890182,1340496007769631485000739367839791082098376337287983896098815567997185059828650331023475842836,568963797081648111722701959240017746786235177994587835147603476561545280502496766400451930293982084570902,27098388713229707026021020586581784,4660951425692861331232374450094225381783306961246219804638363507109640540516939062198334936459937057706450715,402582038136814802204466974,2384766726459776369005919728925376098328239102200251471307310397129241525552271384132758478629908278553125586963161661711249800535842,8478221253777267257977256989845550376108965160049723539701431325457035801082102381440256335519523,8807603649198956252716673156993354292501101881861422860427125609408817607334046108214576777739589362030583588,69453588584277665357588834315179016617841933494600783014430714606078836607943652949078315393395826469,568963797081648111722701959240017746786235177994587835147603967243282503499593049530411948225401278537515,14036408005470609760508173267083055,14036408005470609760543359786655539,8478221253777267213504045594334866803679394394078669475728327191343238043236405821711307379941270,8478221253777267213504045594334866803679394394078669475728325196689928162586642886812136774934443,69453588510943373013025141508791228855741598876292460345166450906965935315177221077465311151879462875,8478221253777267213504045594334866803679394394078669475728325196689928150496794250740298246365148,8478221253777267213504045594334866803679394394078669475728325196689928150496794142634115711737834,4660955911744164781917114420532762542165180094912644596198240054284137754921126128436531353905656504063729656,102049786069959952622968956004668873215497952590627255799783418,335779415573581645103286973026217971832575999837794257639012921856840230033038075390198906437369061973066848091232707678801338367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 84597760763648426425318513459257414066308448939737691637579453350505673082410334340892449458892363918318128138084179512828740512574519043046916766250953629508698668393609019974640523388951875714729990354059287827646926934154161876290180532235859627099383156580857286851389168006528517257120315492651888985685969712239057274859405337158415950902590285900985024415797067922682034583749050428202140663470210491115063174320463771691963301576989782025030568780700451635415223103035266829987877999396489667191081190539633036809672967396635399798852806933740336129590795300206117018129527791556107388992811715803360662993907325179620467267120466103998432347306935151604353047542333794872098424456848692240746947023160300188066503771235311640250645349132701652597377812350027221415260945379427238441952602583041663032386269579078949887683679912008277014314804756384601585470387293163699289044078502149379936084484996439562768505338863116056187554647395965529727647334273015256793170017006771489213215141485919696580664409861135024259324911194225232489657194909590213342327176691414927089200829291699493609501199702679538577347674210598353687892051335102228808618004051087481995747424284460407912361678435349330107686160469460461924002786766402364124728722924024739924511431550522332855000063200812504753125299338350643823392832154295492924954750773385888982350859419613678178826699197867770384227940428440468485687464852379913417571179590857481348649552099089718817365364110994552372963601794000308732190261668051741933617834504429050260132799211673831607806019331575261056182792935101018810540363697860187647013574123008103924217053627219908005329431817255092124009972387248292117767491478028568515644438454767082141230064150259458978740340225005072784640511294411728338048979252883072134712804284660077468231168655519774148688253065529089252211377936888926135257918051486946719892837251099168748099452893055546596114919372687275953062424326401343741632932532362836091831186318316274354465493303160530683040889352305147093822964786731006873451216861494163873474927794267769711766924525678983656976738493098665715198658938995472315211190360562351425109271860665676004924878992416878969043197084230464871019971306501921874468758131742428823028301341616936033987584161406963652280311833769999151006708913897119074969001617098983501042373429650403533679971101069723650637932960042860349098077966338014920059640982871940122750800132151153189442405331527407927533961007850703162906051181146720590983065933821929720711670516271475179486614476393793221628425735604594712763293663807181202738986049935285118831870262161959459907243787657763398241618981039982771456007232513607490748248802545676721682306856749429633720351541161955320115961427183187055502320088706891669886541127844498060069526379192616750223978995815321495375805385291418982169628070244966355146899289509040188589862771360360)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453588584278660125567387977105653152889898829237587905114048090495649567318018301271935569035894903,69453588584285622650877124990095828504363954320998994291225210958539816062994522534230111036293357688,38182514079275920025455611495171894326663893632054587765097607135587722131514780790478637366930503699994020782201,38182514079275920025455611495171894326663893632054587765097607135587499107726583172661690687939943358166510706810,8478221253777267495152022493822996880843262995288439890146906582311609471979701640349346567397499,8478221253777267495119454864229906641052972547836472331042944961557865360701430788994416309805180,76360514105272211220663076940061283386328795471394082668741846183773545902825030349590555538708534801014120882301,4660951425692861331232374450094225381783306961246219804638363507109640541847140722591414388830307593396265087,1034939117892732846716072685769832609794525562553385037991069805069139388161153310340411400320,8478221261734560724128199698819662297139852322799335886805709398316685593637139384091488806871169,38182514079275920025455611495171894326663893632054587765097607135587365281475326501729825608951613490195878486148,69453588510943373013025141508791228857387706059906181762194089697445043035112425232935501455094292613,1137859782614892520340727591474394724736906479503408152765059566514207260272534868856036738203720343462022,79967838809709166604512267733933441333468912263808606621436450945333483151069859103692942386495896727184195297415,78915691732626489318417780426571818345204606481897679319359584590087053507818514521021205235219520348225888428168,9853439018090428861991809268177005515408829428644930295411829257482782210986206180601063549774477517484302473,9706655106667064285248716730877671951197849269338160303492623571762019146916543152884582362375429473544806538,9486479239532017420134077924928671604881379030378005315613815043180874550812048611309860581276857407635562635,9559871195243699708505624193578338386986869110031390311573417886041256082846880125168101174976381429605310604,72151925796941501508868749539086198709483371576059209733319943488930011552488532813075551516042826072089006547085,568963797081648111722701959240017746799720088042751440995893982801469792462521256241283236142163163193486,38182514079275920025455611495171894326663893632054587765048570275454139550784258396432987176341033360588831563920,38182514079275920025455611495171894326663893632054587765048570275454139550784258396432987176341033360588831563921,38182514079275920025455611495171894326663893632054588167028298586769477701881595482383823796754406369271090356370,1034939117892732817768050376440783753901779310381408074673573638658998378296757308362128990355,8478221253777267213504045594334866803679394394078669475728325196527569838464438038912329796657300,69453588510943373013025141508791228855741598876292460345166440009954420103402578207340137422298128533,76360514105272211220663076940061275975635084283157575560198805627747443293546011748594457013423158294573823926422,9780047062378746573620262999527338733303339348991545299452226414622400678951374666742822956201063082516127896,4660951425692861331232374450094225381672838578131663545529167679992189824918352986705959231600043860091314329,568963797081648111722701959240017746799720088042751440995893982801469792543650893446964098223322993631386,8478221253777267213504045594334866803679394394078669475728325196527550033842251569997135051071643,38182514079275920025455611495171894326663893632054587765097607135587454506236185949156130787290034669865488457884,1034939118864082119644113780701774440772256050209039356697207298889144082950932716194537513117,69453588510943373013025141508791228857387706059906181762194089697445042965775693184300119823705284767,69453588510943373013025141508791228855741598876292460345166440009954176744201522698060960485676785824,69453588510943373013025141508791228855741598876292460345166440009954420133113139150189264019877109921,9706655106667064285248716730877671951197849269338160303492623571762019146916543152884582362501539060546379938,69453588510943373013025141508791228855741598876292460345166440009953933266150968681551709493109301411,8478221253777267213504045594334866803679394394078669475728325196527470798424116100429533809844388,4660951425692861331232374450094225381672838578131663545529170603619967033344767028972062290427112792868888741,9101171472046152681887956761861150555619318002271596557988240124370452870680099392989119786747392606825717926,8807603649199423508030416548943968406359157317519131742778776389874474454114353318080705559746469489780301991,69453588510943373013025141508791228855741598876292460345166440009953203079593359561316254779296555176,9101171472046152681887956761913025411708063599370005379871088400885150231049524109233522969265538076485197994,38182514079275920025455611495171894326663893632054587765097607135587454506236185705569140299414978914944620273835,8478221253777267213504045594334866803679394394078669475728325196527550031423809472827931410669740,69453588510943373013025141508791228857387706059906181762194089697445042985582733812866204222091272365,38182514079275920025455611495171894326663893632054587764974944632036010977770604824914510742059298559207076372654,371894615992552173485908900639624480384951868395945687308520381311899273939305055605998651159734167214915189517426863,69453588510943373013025141508791228857387706059906181762194089697445043035100335384281415218056241328,312791155649379996570671651912166859485653254726057701760779045111806423800157141250158945018926220361855533483925681,312791155337428336848532369368448158324030616633791182971277863110737854578698809267907775737111989800448560042451122,69453588510943373013025141508791228855741598876292460345166440009954176664969732815879839059317727411,9321351819491236688675296607299591611479433483700313152824847368922163393770932900763362457816083003674304692,2562385144524212935463177169866327312990458811464017370895769933125901096679632767325455909390806939805793375694962663605,568963797081648111722701959240017746799720088042751440995894205928709146779566603531856867295479195607222,69453588510943373013025141508791228855741598876292460345389567249308493789548813271692113801709199543,4660951425692861331232374450094225381783306961246219804638365334967985330419102081786539382169792769305977016,2562385144524212935463177169866327312990458811464017370900708456009894389350601890067079421530814425415218863380738711737,38182514079275920025455611495171894326663893632054587765073087206933644896884544061077801647395883671515731959994,9780047062378746573620262999527338733303339348991545299452226414622400678951374666742823989236745608760500411,69453588510943373013025141508791228855741598876292460345166440009953689857423846463500622374495166652,8478221253777267213504045594334866803679394394078669475728325196527619368155858108209562799677630,656327848222774820299548217279512239335186071117322150650778736956102299007893642215836667472908690642675702696091839,853697654552987752604190206209183844905397420077022732672514227395415257681026483761202843289895434006324259872733341841509023095359201993662656,568963797081648111722701959240017746786235177994587835149431334906335181123983884366626168344916852318401,4660951425692861331232374450094225381672838578131663545544141495998788952258723141603786510160633320316182722,45397291991281622432986998735946633550753953634405268101331868137378654576471973205508007357637133041624758198467,38182514079275920025455611495171894326663893632054587765048567274259992063007297239309676807626737151847891574980,656327848222774820299548217279512239335186071117322150650778736980051926740292120711656908167168822744593354094387398,2562385144524212935463177169866327312990458811464017370895767321728979527801105137565087483675211010861662998276264272071,20991059103942352367314347375544953348017838583513230302445566909309320119770901717853168396769939715353056182119404375482568,38182514110634261729032023363297189302871127857039109467597009027937701794805582159103269829219344836334580768969,131515960004508691306856167991925484967696458135411279698717972138755257942966946325809958167030898894,898207642114713798592381488083260065952485056536485783367318589613897086176563155361875411417607453122884,9101175952356189843931017564650987964917723060499394393623650057606131186480930414812944852796237032332566927,4660951425692861331232374450094225381672838578131663545544141495552741373204138921758190766921949082745414084,109644487562831274242234102746419529249684191829433903301055138011143498433545041991456750310682370540,109644420801004736714295291061298570669819621255510628488516552102547254663376425064947418030594433519,21807385583275738551651967201512973629112789177512217420238061875766998108242916638546071663027837075348415512084283986599625271229391359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5571095435989621689681622543527596592903641532679826318048410806465982725200914171056908090721240924754716392634338288442329324265563160895265149355271526988579174116377310629573499735394781968441681643770306950484606086817572161016400809986158972182828257506270800626631771880426714074643158850973113765597930866426026149234701828579362055915753244921893872144271746264242419797759980846808419373048671599020472217433409309390872774813271383430361341305421435773077681592652661298109892317068801902591656949746913451337243562533719416978689186904500833256532333562271938029786620841297344536927166066013159256037669054447600310258147149621989522357226614445684274393822255311756570549899239125264088488402851680321519467518983151346850906858624792178971831150358469827865260162719274768880729486522918035569802205470065238746583450304932049183174500896823943968764856675270918761685468508770639353557910854170347967144895928575683655270599321127945518158841333714087687988008129657925086056847781412646263753907895183068677128511817593522098929192028534332126832926303251811371749931161661635006540627355160430028076387518438396215477211939947518997968929406905302217046601881028712130992673410640530387927872085005678051546360997741322144270710951392561588480126138955110562630825894388059087084544894279992306682029802984013028497853849767054058130146017287922069266302557050932245228852979310395233967708956760620081392397993312618088637391822815975812822259704704764241012224522106376255379543417583234005908763822644386741355163692860658939216718412996544871651226671058739397797572294126774360533324407418081707661277317748174589346225861520145402245273355332209675318301229238286892653568131969226439343064240848281595541071502842145239753646753874589679212696145852275747965438808235868593490729626298688942923104879703274813205569748792360745241748550992163034174518855435735690493258216486365194993312007747212387324282788683678779524961491321680820897511817685119481283459020944865901687915513493177196389848027281451450296954057198149787533845545421580474670158633455199173481174789558508622625154205488626897229397978926964236641901304287785162491163464182040203741041056713857665550721842909404400620206636544275903023741305336637750504912999975180228524238169917854533223270928741456831467552892578454881103064268702829385779146849488746750258957671395943320166013328856927451133818072113775579052737421571744810575923152307367595002874526808645322914950420289522828337398580772113677126770268207094005138780247554992818196425524162336945910863803316601148463714544689843123261917874971244886655393983953049982917428795645215088096708351920921802113421689293293081464990869096407116956225126124135283565460459919273608055305088529422757869831809107471129641559996282307585987113581350164873255733577991824046742357907230133171947356571012261336551634719447635289260798444394832443927762221740355179087783454587590229993426419553055829521211266505567162308080838621892455552757153731139794610009079453076865717037501622285749187526098741878139050215826582082460061698245486647694227137787296045550726864846788933279970104684269536732)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1633829188361797481423395546970741537289787785975878716190419792704215966994570816713885065861,568963797081648111722701959240017746786235177994587835149431334906335182016528764889172789860217716318857,312791155337428336848532369368448158324030616633791182971679597654732792779720930209891996420782354537402506124829324,38182514079275920025455611495171894326663893632054587765097607134491328278238008516916376674877766650203476173681,568963797081648111722701959240017746786235177994587835149065959497002456286898610680709978821361202734053,8478221253777267213504045594334866803679394394078669475728325197176705980984434232808846521377768,1112347978420169043338673450737940728060611877197399036027567837669494354255156619930935337961,4660951429520617020324953225075460308523162855866464347251266781153673593973827394451455008466520613691958268,101234008057085456945376156964285245773958656365922997891171960762443445742981250506490974958665966025303756400066451018124267969397578114047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18879896072274783048605788779797206933314431814577078980691870222500980266181004579415954515104297829151872070727645811769147688321347495977526585741432203679755418528735153503925302308394952550254397300046164719297740399256948260640517802759666824738938518066699305208612333731122714560504375982019404045571227019356420443445598702298898047889445423929349350222255460618970528892916919280243925620614916415762889959210254382103860210584879478821013690419277504933170461862369926574933705607139020265998532141412595703881705270377488844438314724476998262104136811783165777367673683773830400815220903568017119125484327577316452684879604524376512791759677331657424665863394172662073356143217947447050151745027712268322137280878210569185984099100651205866824070575173367198801624610269524222232938644420046356550766175313049158976437030966206478836944690494738060748398565091986618821476524427107308827717338032606364645372844642896092708460266454415285013056436533950433757418495042402192728615740416628157856248310601563019427210273626502697522898014883009390004689673962339563971311262797923901842125813218963153214596514609157440730078549806657765784481855210180670896822963512767970129367128090313553004642391651259329524160849754629441420524524616927001762562320435803302365587712456863481001487101761644841471397951618535099647186223600711093281630509569993405329620283842527516931161163133851861392376487620767429895730401544845120449419742939213447150455617013316992468745309419771432372750287557084601741820750516308545245349903931119376090956399062780180515365243059274729820225946853125688596475258075331619815840842533341615319731919447795545500307810632250488621731088227175744407432285225594931293500714958762453605678690572495768964448915330996326077157134546988727605093536061468361952560747212328122164335254772484645559093982546553175341343638532845319485456451308435700167247246382142194655307431402725985562504019354098835602404400426622192024750750423442060652324368607545501766148151387497845955026877194696431537773151359880337833196899176494458795318521825145410661496140343011665633834129816204348702466738406789245396123488444799103011328362868177188188795957741155979537325181853377697516170140098442761535286949697373578138023763077325477033189492845165645748731412238817391324806926248431767181286664078054010086429900994011860036928626724306563928406205094544143414480481484549687894955350444405727114577478822641052960047602241711798347228062598872319354729217131833428706203864683934847642993995504707821123426367287853154141482947337176331566687842358883204676739826706618537266959012128091878846882047581112046725664501877903626650506265506214573803083467315984981633039827880783428164986031151422413114615790381228015231105582361930857794960026876466589768855847144431133907084470864622328642376140880088876)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20991059103942352367314347375544953348017838583513230302378125898197557896446726820630379316531425773811191228936529056474127,2384667895700191233506416737614295450013297042759002537208432017899873754245821699439982044787183529420158497330062270181434202367010,8478221253777267383959049196379394147025693881208990897302216601394689091824943042251422152369290,4660951425692861433089147591993186701956458301752670814953946384271492964019120841079029598618485971893724300,38182514079275920859866298566367140985437472702157925865383836087077246718876933676105172699649520459191016334477,38182514079275920025455611495171990669300973165103223380896946040819293541958553153362226487530207531458214601870,69453588510943373013025141508791404101977556211028465224257062872717122278112207919772059289574810768,4660951425692861429015075760837363835232985389035861277085613119760101368977170387860195366489996098613126289,35534320707622039817369240467926521029108393549491415777388748885989346188222330548799286175028198059815642374102040686208147,38182514110632894630506090891892390025083306601666488668401342595215313717845107191896747978855240456853199627413,568963797081648111722701959240019182403400140480745187117113859064190359899776619819006514883753278547094,69453588510943373013025141508791404101977556211028465224257062872717122278112207919681982898980889752,568963797081648111722701959240019182403400140480745187117113859053298665702295207278034677798867054994586,308697109349903941006222798313111879913559380365930954977607322102532226167804340978230192227584742650941439867612837188118619291,4660951425692861331232374450094237142248653950818264572863396733453847428299051199195715976483279868061131932,64636259203302911575417764804034181648707297369087054894454712987894429617088846047613674477833897035695975933087,568963797081648111722701959240019182403400140480745187117113859053293347167679668315895673976062333789391,69453588510943373013025141508791404101977556211028465224257062873382060794558324282860669585141638360,38483182627596004523142909570446398221593924512934461124875784811525575371700168244268571677551983750851978175903,38483182627596004589929172087745329348551784022832144674586642535427274117608812657368857704970413805259557283232,38483182627596004523163280927406161510160898295401712437002123207422348214642646516359777150985333947681434871201,38483182627596004589929172087745277473695805705176594914785358643244555852655682450396168027972778260177478591906,4697654129345215367372964784874227111458140565057005694394850257067288689116017611733726606758100810109920675,69453588567983864284600728646000887615512197740043996627775700929466192649450620512922846952780047780,568963797548923816219449302469574538548125251857058997487609683142898360991674567286168006413882576971173,568963797548923816219449354344430627293722350265880880335886197840258730416390811689350524559352236451238,573444107586085859280252092306983836953183479654894632897542918821214161822696391111234055258308083819943,69453588567983864284600728646000887615512197740043996627775700929466192649450620512922846952780047784,307606752967838851392222751110707227223207239208145309048299664247573731976619,69453588510943373013025141508791404101977556211028465224257062874046674792450782219312573115281810864,272039155972581397014783409,371894615992579050971029595501647963909670667754314314840077698335920208477545015800826625192055356093313609392825799,38182514110632894630477572388102157014386528766997163394749759850486902841378119389308822148210031959750194865649,1548819883780305474122037159666311501359034051145511423789088300674420246134224770557547515742801912902706864729267215557249329762686892157019647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22543460399203969549031716102682198710288143653346896977297851960257308658656911713358681244289639269895126118203374674662868708073283716984028264663285258306378948387411812175862028524396206269405684112306373557781400148236900964614813144157077530623401362454248340094373788203729900213272330293416999219136614404318141699104688989957441489758735738535425608139105279188762410675972627006734060643955247896437665776349479657899380977842930975277956463967700890288163806533898866836093593598919722402120115216592560351927250244965752283551691665540281848326500255039173262847283247466021995754821676622340402860898524741089606398909086705170341822306892784733570501511214774192993096589051755766499740947641881084545609867932499104887539525313635668156937236430032874466916369909451480980156055691656996814514693258504363168299713877541914447757880088317144234695167345262298276004215087005843674037590574472005523240822624497525696920017267684889728751020242579513675240803986094778308094783896543944549131629340609874888675705300883890325425235072949209121515030447123872318778973317366712530482259616338026586519465268951453203518848113465012168268192981675834874052581790882795655593251424006334568191866694743723616625414158901080987213301041136080108121713785708528552438956793413461664228260833841652975237992623640280442476531448078654213903631834462523059534481727206871427292785423179615971377482660786973448056980621030604411438623120630804382958871105935259486235496102061628440800581560263333287854685347344437541744577477180014424625885193257088454688062350702906598621898731908816872555875451892227064579982336769021509000753289171012128256078045878680874031100543917327205230816357681038303833998578890548031760804839693728412356871530771793030943680329486844019191870136873138389810868516876048170258812013736098643102746239340884893385254566543762872457544900148109529698527198429580391231334608732935104233913856195563685564295466093267812203474210498040917486035951679111351770724475550714595521937248886762448060130673362184583514966397522109313487210116545626998446696661795763625109352040420845333997738767275646587778078180099090741100335781318950640390266810534634185100403197335190945093695580187226120499823436226688121856653161111254160939101180934093415550700913115908368305296172420493284265178840269814746537318781518881309907607935667499035558669632221737103804127853740405980625203713359629674282897181677203465074383202670284985196287554422502290565342382590749897089143574722205780017453072590655487100427069992885810175005107565889854390601347617176189262362696917319787039800705841003925020447302152514750765606642451787157162041543895364727159875205126841169952346064805608843705944431401178181046548494111662252194860520138803350839008061014154420691946232929508479569115083949309865355515073526112041318326708474743569838299052563827816477432862908328034456773591515760223327489088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221253777267339494886929249975104374435637872834281646542489707533344657052686305995400521306,4660951425692861331233370189377604095396849935230260414549399496742201935656268364812291187312082881261708892,4697654129345215395891468453423630784170276881015551470246703830933922246357993739511982102884027475442116197,45397291991282169546049540447394191592516917633265491343623262403201514406657574100904274241098905682630884304551,8478221253777267213510379961958454885198964003459249414448488158224929378649290862285751266158351,568963797081648111722701959240017746799720088042751440995893982801469791569986286492310451274476758869782,2562385144524212935463177169866327312990458811464017370895769933125901096679632767325455909390806940838955167808208611096,308697109349903941006222798313111879913559380365930954978159515730168805572078710781242528303042178643003915873170801333243062041,8032477999572977350579135126284070,4660951431434928659831790436928626175148419629512346140170771299832413091596325502381001922801952168565909384,4660951429520617020328435580555703912696662470921163640472831684268338440861418191495428166184322303136999337,4660951429520617020327938257319295937293644844090652656000509906184860737746899115175075423485061165129771005,6975438943549089910925135772061143992051926116238516666146722608245359204041685899957906874035651410542746677395029042158626569574024309601228366334570377881599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 583650532664632072655493106401122460314446388930273928072743892967610124611622503858545072172446539023506737289507790475056240605428441097417717289313203219146511414027680371788477646293692545848513415264210504155266802818902202270248970273514907817438629404661743376249415111325305387046139776592411160714190770565961307310627574798855194740666151504897222997679314891514310016430331480443428749985439300459990662811863505179979455754366214789198416469640096403231030363879686164535084046140086380536362133223795519493338895993545916300726443786625402049049842082957706313694385581099069235505092096913385488289881615172365860386378441289048183433433949808364799241934201243763670801721381158577666850334363338068557853167812220354648273933966890200200997359773011583060489759108071909054241561183287729390779741726972003546923119794178253029705933896372995151913897282648539357414840413079988994122300469325600359020070680352911455055167688027244553608190538173464083910634482450367733015280058948927124368369054531375401190013213526540124048081992292321569579861139656368565908578681598193683825412853736636870224533247141565032459676723510253965537699092536695483409685305201062187421584155921412601906402140350345248263736942658400830520820395957451328976373998898867802482906668246905536751281360694649732365696467209422813232354680914456246804794094373114504032217656455546037399093584196375188922196180830134070718085770554975360369744182767015398442273519119620698011133973244012756690509514877441795569414413164586841384134848891486359770918211863280137626016162471027679432303773271244403081720337725152326615499836394453704647431499530786321849000543173767177354467717666829051789598849486573845622850772015069786389623877136206624139056839068581213554342114092749048148168245579815547308825150369048869426218172044042978685854283342102416760592280991282897149443234518760854791014956818070209920515438097483420831862304757404232470649829223189137723755401346662008969537606514304059277698615165356872064021451312592768266886038381047143665739980317199827858353152663309046753259201724288730540097626949889584633363700978650607806175917047269825374118127029894757476823939233004959972443467403799029464654443184982921597289865662436334678247377146725987767170773835958726221440981594216510475832874288253149543530240477250307230781436154017232131031746990289985173923710241804455749213449366638981220258789425383907337199485579981351960189863850184087018154555301238479045928949410887195923003764539055779178035570834256165802454138228107089537853944978599433992188862837645627873499636040346338635280044484971505465841848574247789804899318727591589869866677430461611207923951057675813071413482319727959243161280109762873862474211463917736445119708019992528950905503730360053987765770271324915667215286353303492)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8478221260739914251305006807198171722512679883111538108468826757618940382210793102374721785276483,8478221253777267465503819894887051655748610943142053234029168477376423176439210560073214451624060,8478221253777267406191130329944103668351323002877069205130053657197677387400799171770743043238024,2562385144524212935463177169866333778435387983204561763830233349819640561576023249220268743015613032642528001491105589408,1034939117892732814148443065714705420371019823495931332486367821841732275198184282526171900177,8478221260242591014895220165042789474365859043011081957671479040340854540106654020250336007137753,8478221260242591014895220165123674255099293380887505882447061382755233981534335582663143925590502,8478221260242591014931406297451510732662269142031660908497398429182505071593758338556114247985654,842213476647365326542611322635243839802594448559104517582741068445959816561117376664729454323353277016575]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 156726625221294730438662521584694664709338088225950767722756079489074648350408123987035998216269005064880343932803034781727969226888449860798527491486060892957396215751848855890375284801632291209105974523148137655822906301126257658642116666882500804821799883279265585319228089451115358239520699106711614161322205033199611335726604718165930592366541428809698440050303682737565438071618909193905185536276591699920709526423198135110816795120440312539541658506624751104448431405078321836334761208967951853540071643140846562436615704251579276216246922144871049677079521231746394258928802772157165354102284667619917164773936552517654041533477937095367638161725213878373363994269627868391301215195279846792990155757830867416261621321896421717538211059269849490434623333248248061144586208352336795041326269770794891215941517944905377104312390241135875306990390950413866242597328354675558066296737432022553441628167337489644500582568264454932948345415666637584919593938121528302255154043558637452112019444429328701742862776916855281941787577468474797138361530235331053730133552259749736223074057298071217358170983010804477875369804944033314235067840842930438313801336884084451569527544113298163168410619938021288777283922546562544489576755346119903477996760924628950400429182653868342992685922896808398701984783181838281797148658996183214790615640800229406807528994464558236769257795561004683304477592581510436050014964870089165229007083684442170479235993169007305064740432960949516308544681419802248304571697036359919504880237098007710984907868983896248396358619272630764549513768936622095383505757345583798931311042515110280547238766598623623560242168101895255551105908510846630920015713296095484812692797653664996147423684051362462435168788852692896924562195254816163694407833635888193542792135097890654178647856145488311211326105661874509803155852300653803165855713368652769598149542514038421479860191470385442172183128071887114626447044501161626353069099756922189000476273126801546026143940244893600867750317387972990944716095582909958886673921888441149978656278983719152837253286131241114454172188693287134676571337374697114087635506014102314395699000495308691270393272813037199146693688331096523899931481900389839622644314087600221371332132576787098845629784683284796219458654859996419389287262036571340042993825863208857741851015720540189037847155937556317580745559064671920449356259080080965078163834141093666553178595079187808029163684192755595394398991481938500044681574816393010776926843008839179594789287040557306080613339909946104036983178943179502291210837165549458994558084438107224332565742297242304378769523376146272015834507108988935834470646299664126519594256231893902809854219097650078792011707315815611154492775884378437083562120316377789289407677042599814294667303891154603699985035640708591754654980962852455874572403738621898669410992232831818071555957048019930147038572457974003790427672953336475854419690578685082260327678877811773835186168703380099497885283484041518767542259418748575007714646244605419434181109)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341539640236102104866420252126510134255797843180235152322002164584374778354800372248]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 25 s13 10752 (Replay.Compact.unpack 25 10752 37777992158778551545822588426486515746974909636961324491445427331797377053336689338439619772800240844872829366904830258826782967984)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398009417363345999416442419753371979891346427889905303560 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10776
  rw [show get s14 10776 = 32566525367594646634398009417363345999416442419753371979891346427889905303560 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398009417363345999416442419753371979891346427889905303560)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398009417363345999416442419753371979891346427889905303560 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398009417363345999416442419753371979891346427889905303560 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b125 b127
