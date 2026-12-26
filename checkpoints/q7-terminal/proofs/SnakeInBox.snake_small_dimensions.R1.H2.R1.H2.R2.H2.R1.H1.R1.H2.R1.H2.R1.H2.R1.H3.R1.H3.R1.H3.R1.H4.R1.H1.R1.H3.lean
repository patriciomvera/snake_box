import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 57729259741193)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 44535522664463) (leaf 44531361898505))) (.fork (.fork (leaf 79715733987337) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 4260119) (leaf 4342039)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4374811)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53330676293663) (leaf 53330676293661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 96210421866511))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4358453) (leaf 65424633258023)))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263)) (.fork (leaf 31339772813353) (leaf 66524279136309))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 48933972287557)) (.fork (leaf 4227397) (leaf 4243781))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4342087) (leaf 4391239)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 52232104501263)) (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750363153) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4309329) (leaf 4342097))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (.fork (leaf 117104230178837) (leaf 841863304062557166928214507588)) (.fork (leaf 52232641372183) (leaf 65427317907479)))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 118205486653463)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 53332690018391) (leaf 66526426882133)) (.fork (leaf 53332287348809) (leaf 66526963769431))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 68725987057755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 4342111) (leaf 53332690051105)) (.fork (leaf 53332689952801) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4358499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 67627415068771) (leaf 68726792478765)) (.fork (leaf 61030076637231) (leaf 906244044492249402425136169038))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 63228563054643) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (leaf 66528440377399))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 926053502972486242928262037558) (leaf 4211063)))) (.fork (.fork (.fork (leaf 4358519) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 68727732084829))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 4235779)) (.fork (leaf 70927023808609) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 107211310260227))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 4571525))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970595771292620742025836265480) (leaf 4456841)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4571535) (leaf 79724190703633)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 990414902064831194602836918288)) (.fork (leaf 4424081) (leaf 4489617))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 134704470073493))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 88521223397517)) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (.fork (leaf 87421577519247) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (leaf 4456865))) (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (leaf 4571553)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 102816082665643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 136902151184565)) (.fork (leaf 1089462195056333739222426124344) (leaf 4473273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115691405487)) (.fork (leaf 140200686117051) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (leaf 117111478853765))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 119311307448517) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (leaf 119310502125705))) (.fork (.fork (leaf 128107668971721) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4538827))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 4407759)) (.fork (leaf 4538831) (leaf 114912858317001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 119311441764563))) (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (leaf 122610379350171))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003676356763)) (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 4440541) (leaf 140202699579599)) (.fork (leaf 140202699514015) (leaf 4563499)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184)) (.fork (leaf 4473321) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 134706483601589))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 141303956283609) (leaf 4497955)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 141304224686273) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 11677319179) (leaf 12885426187))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 131951059927056) (leaf 10201751576))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 105563317338136))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 131951596797976)) (.fork (leaf 12080930868) (leaf 12885426211)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (leaf 12214362166))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13690830915) (leaf 13691805772))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 131954818023496)))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 131955757547606))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3776523) (leaf 3776651))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (leaf 30938365968)))) (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 3776659) (leaf 3858579)) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 21543190552) (leaf 22080061464))) (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 26911899672) (leaf 30938431512))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354350616) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25301516340)) (.fork (leaf 31609749556) (leaf 33354580020))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (.fork (leaf 26912145462) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 30938759232) (leaf 31072976960)))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2302019))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2793539))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 21543583816) (leaf 22080454728))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912292936) (.fork (leaf 30938824776) (leaf 33354743880))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 25301712972))) (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 30670422092))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 34294300748) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 29328261198))) (.fork (.fork (leaf 30670438478) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 18322456660))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 62 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 18859343958) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 20872822896))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23020306544) (leaf 23691395184)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (leaf 33355071600))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 57729259741193)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 44535522664463) (leaf 44531361898505))) (.fork (.fork (leaf 79715733987337) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 4260119) (leaf 4342039)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4374811)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) (.fork (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 96210421866511))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))))) (.fork (.fork (.fork (.fork (leaf 757673105447744465411428859922) (leaf 4325683)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4243765)) (.fork (leaf 4358453) (leaf 65424633258023)))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263)) (.fork (leaf 31339772813353) (leaf 66524279136309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 48933972287557)) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 4342087) (leaf 4391239)))) (.fork (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (.fork (leaf 4391241) (leaf 52232104501263)) (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847)))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750363153) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4309329) (leaf 4342097))))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (.fork (leaf 117104230178837) (leaf 841863304062557166928214507588)) (.fork (leaf 52232641372183) (leaf 65427317907479)))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 118205486653463)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 53332690018391) (leaf 66526426882133)) (.fork (leaf 53332287348809) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 52233044189211) (leaf 52232909905947)) (.fork (leaf 67626341195803) (leaf 68725987057755))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 70926889394269) (leaf 53332690034775))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 4342111) (leaf 53332690051105)) (.fork (leaf 53332689952801) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4358499))))) (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 67627415068771) (leaf 68726792478765)) (.fork (leaf 61030076637231) (leaf 906244044492249402425136169038)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183091)) (.fork (leaf 63228563054643) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 926053502972486242928262037558) (leaf 4211063)))) (.fork (.fork (.fork (leaf 4358519) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 68727732084829))))) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 4235779)) (.fork (leaf 70927023808609) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (leaf 107211310260227)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4538757) (leaf 4571525))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970595771292620742025836265480) (leaf 4456841)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4571535) (leaf 79724190703633)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 990414902064831194602836918288)) (.fork (leaf 4424081) (leaf 4489617))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 134704470073493))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 88521223397517)) (.fork (leaf 121506840682651) (leaf 88521357615247))) (.fork (.fork (leaf 87421577519247) (leaf 106113677910161)) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (leaf 4456865))) (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (leaf 4571553)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 102816082665643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 136902151184565)) (.fork (leaf 1089462195056333739222426124344) (leaf 4473273))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115691405487)) (.fork (leaf 140200686117051) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 141300197728417)) (.fork (leaf 141300197695649) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 119311307448517) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (leaf 119310502125705))) (.fork (.fork (leaf 128107668971721) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4473289) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4538827))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4587981) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 4407759)) (.fork (leaf 4538831) (leaf 114912858317001))))) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 119311441764563))) (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)))) (.fork (.fork (.fork (leaf 4407767) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440)) (.fork (leaf 4473305) (leaf 122610379350171))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003676356763)) (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 4440541) (leaf 140202699579599)) (.fork (leaf 140202699514015) (leaf 4563499)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184)) (.fork (leaf 4473321) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773255855)) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 134706483601589))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 141303956283609) (leaf 4497955)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 4465183) (leaf 141304358985951)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 141304224686273) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 11677319179) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 131951059927056) (leaf 10201751576))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 10200834072) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 105563317338136))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 131951596797976)) (.fork (leaf 12080930868) (leaf 12885426211)))) (.fork (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825761358))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 131954818023496)))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 131955757547606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3776523) (leaf 3776651))))) (.fork (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 25301221392) (leaf 30938365968)))) (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3088531)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121299) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 3776659) (leaf 3858579)) (.fork (leaf 4071571) (leaf 18321965080)))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 21543190552) (leaf 22080061464))) (.fork (.fork (leaf 22482714648) (leaf 23690674200)) (.fork (leaf 26911899672) (leaf 30938431512))))) (.fork (.fork (.fork (.fork (leaf 33354350616) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3776547) (leaf 3776675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326))) (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (.fork (leaf 23690854446) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 30938611758))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))))) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 25301516340)) (.fork (leaf 31609749556) (leaf 33354580020))) (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (.fork (leaf 26912145462) (leaf 30938677302)) (.fork (leaf 33354596406) (leaf 18322292800))) (.fork (.fork (leaf 18859163712) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272)))))) (.fork (.fork (.fork (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 25301614656))) (.fork (.fork (leaf 25570050112) (leaf 26912227392)) (.fork (leaf 30938759232) (leaf 31072976960)))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2302019))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2629699))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (leaf 2793539))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 21543583816) (leaf 22080454728))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912292936) (.fork (leaf 30938824776) (leaf 33354743880))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 20335657036)))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 25301712972))) (.fork (.fork (leaf 26912325708) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 30670422092))))) (.fork (.fork (.fork (.fork (leaf 31475728460) (leaf 33354776652)) (.fork (leaf 34294300748) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 29328261198))) (.fork (.fork (leaf 30670438478) (leaf 30938873934)) (.fork (leaf 33354793038) (leaf 18322456660)))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (leaf 25301778516))) (.fork (.fork (leaf 26912391252) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 18859343958) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))))) (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 20872822896))) (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 23020306544) (leaf 23691395184)))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (leaf 30670717040))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (leaf 33355071600)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584537099585700466689,43893531317140859200334999466348547,329669314667782341886561420658827857924,1862084285640941804983915515912,249914984625692740376979467474434691081,186104251986542214890497141950568992784,186104251986539797038821883895200616465,204715715923834479875035254791665913876,22717804197570936019325552790081558,43567507215594198805125342282715160,42512821916204311943080085215842329,180786690887057399296261342489443831835,252573765106100831984798803976665862174,180786690887057399296261375476134842400,4536095224758256227553485590561,32886730854116157514563312765433374896712696565797,249914984625695158228618696732784168998,233962301564917945434038904101108486184,43567269502090665129625028923592746,252573765581478272060221599536183152732,20771485298711682736296312020930656,196739373710084838569004015051107209313,180786691055417244786286724495748370531,140940972132,145237708901,143085244518,252573765135816230549585931148931764327,35569088025425112076393,42269670743487100654289191162679403,129667010670,139865002095,212692057414605377573633345066795798641,3723878398533872701730916634740,1393966071032206892330924618769496099524726,2341300881777161219535163002824500014649519,212692057929625910616795628322530791615,51227231701755758658126359691899520208579056389600232361726146,162180745131974368052331511499049046215,329669314667782341886561352488838500552,212692057483959033993285395959386706121,25962752021863400093072131648688381,249914984595977343288003923809345999161,27388731438434920732777865464735889314063588822012153629393566887515001151,1644360053834124851057981014944967000494400,1290475696832765104652269197362967413690701,186104252075675106644611919399380095314,162181475219470175152569332468890636725,196739374185455023761037313553412002254,1889923220229503109123434658170444781203012348648979900221394929648384616878412284,24016036828635119678110564402598398,124962361081615116422580260019468276223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 777598451175107819966523437121163455142401912655873891993074410799153614615944248234365011066908125570913157172902664156775904889995363553095450257041378421552852773062019268874200562188384354438000721775542389787592622380520833025314310433362305895194303070442197534892907559437696724192304566114148263376991557093923034505048234542399941227478744351002777845828548719845922644305337325363179555058935521231125401184545893268760581856408629699457613235910721735360920366332022441773744857812037373437277778683459978752324373424801516531586298342846145313871604403973009887324744498372602910739779494424083772241651979495828862393102599511065836759432121515972769886237056297223319577141597940969317341403068388912763004051160819500168149207006249676554476698538105660601016766843480315992270520614749045434057799349988491772319164098050883482433221490050516154342322807728834445203033836766311458755852831188712808198478084520001769424071257893656633749818143337456201420941295095581557450230709164949800043507956335571865743510091315919493167539524099267502294738486104059847466281640547814187206893714199684367169791563500793162485531450161094932050077361158706608684179053989550595680060767131572110795294063055166999579079262941731730996717576859813162146051736972658561403544074876302781107845706291823635295116272680317079053856550969453126868753846730022345271253654566934143712486039330592822871810088122624414485198749331244703400946452037122737505492863255213308359882635783636505043533203875143229782449201980767768229080540313755588862949687981152588233648721254393452480199171447955395786628791542017728742724962250487184721684879679951228417104211102277502014203000946533315074909409387026369364365320906241199118486392479447345085340174967340176585275701244727398176064728939631223531559011174438824585350154096008834741875085488329754299426634311509606364966340744517588441937251634099447575666803284329436087969170331369644790517519383153219094750341701442215939499511527580671202919608912337053037855639751119064603889573015604112851913104796107311140799081774896257663816615474475538639193711851318715117641673137901788022564162201148309665326905662732371860174051809645549932756092517731663297980228745153820505591731332966214874889890817453330156483087566145878417461054019323178614188297656780524374970735988427283306600261386206939196966641399200123647178430705109416621078936820462810776799411807743773435080143771682895702598684997794576869773993591211746851250798248558276663442275329228536632052369516056028551106031982006688096616127014614953215960220892448553717534233653989396707547609039973462590104450450764861074974083249680801498988012356615688989279468102038343759722088882866292718107454258937169837604527493629568683837858709137209846984300920401860200074135202240499535988344922746706748233433829288743316722182554030651020397568380675264945953169674562412266931868231237448180067881968990970616218646646963480110257522886270578284075005716756795455882963484462577294803993550)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962722379003041012121119165551145,186104252075671479867369263687937561138,43162096766047774152942870219264563,43242750948432238402841872903017034,30830530399284353119650688324735681,252567355894381476621443718037472711363,112105111131176153656699220776155278276739488304686038375355863504475338233675521716605780336712979140,105543358956815181883007561492891147734861762718442357144144448535568283631091307669671991879722439365,285803329829594543882776625237187826375,25962722349988821341376621411570379,2700651025758472944734267859712008238142158,2911758290802637286683556647631,2341300877963929563555027474510490168103632,25962752089568706389893164498195154,25962682735907564155164629111149270,34888101785837554388561591848637143,149533594328,41657524977320113908159717963498964063937754141411,4575714140242945341170752361196,249914984625687903935524994637622907630,329669314529129430118844100839923421936,329669314529127012267078770800868201201,291386100670714598491165426,174173773106205831246319397640605465585600315752056489188819873510606286827810255716966006442234765188141505342720391758943103548300458038007,44542568424457712653901311507501817,212692057454248473050364196373801210623,41945152189828673927506035142103808,38133366589275718217158620500136706,30830976061325863755319075577107205,30830976061325863755319076650914568,180789044280418483373714350468254405388,329668097554835392831448998308226798350,1137509385371621685994188157317080332076561649256305424,40242826342711010456606833787802386,218009618434841479800169116966624727831,150108592474269049842097294370412683053932589872891560536319524641171075989778592105351072861567161114,305741587804222453912633502745214980903,3941850149484205748954369037098,3704068939758483449699226030891,1383005856507937219655295756560047774142849795557298996,40242836246231324739578647056716598,1644360053834124834132871930343378427253559,200734117808355358642840545602935657273,30506011845625926320801133582652235,24015571422417713554258430401975166,329669314667782341886543331485206188928,147101122727704344446659256410037220122390199198977437358168193207034586220865536488181991169081840513,220046932590523715590820739,15725366300434135969410183173331426534699539907115458643815430184184959049753497768838,171476334573531860769539999293702771592,29775706427637671673137684370494352,30506011848043777960030392468935581,1047163324500805647171945854303979894759921187559280185601613114998851454553774497444824978354,25962752089563983933327306921513919,314018409364105431293385878005791178720525454657317247559644590467004486977051083693834569781539080323057434893587398,4734354587784500026420398068605022462602779035522935778024548387636977154866842628215236205991183709273953279]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20309181347319116879004832365183081510416095243780165732653540119354572700948842610255131785261358941929876793136752622748872065619230273660710329622647136801854690407662339986761618678802021131230714916529566266576613026022010685230876540681686191418013549849517827113576497042944636843209613330454747457481534122583742708416513001895286141629293952200855370315744505195677699705817984172982568007093469001034501419172209687861624517857783227593644957679061124255632253179229177615066895520582096585113044969206015986454417202909652916233151367765299491955705450498700865716991327059196940926175026298335233095677203631697032131070645291208181606334966860777746428935541389556674946448219393228633225486445618651933758458662211402983274403361824603321305307005771488928700567731977252049771490259110396381500357923192028858087462362947587432526070629402895980043810982858831997638108421660216473517432372431062762952979259144751628370629623736161101888730601635376418021415856060426643376430845008058703222638436673060599941379870815906472483709246622472106084387637870191601304464490614832649091321188529472993799057934496956699931791376523178897198115845608117274893699702204567759127057540630272203978757537841672101209096934088951286137512009551111216547647957682584880774252438905165702732740591012928797397541549129845955814278989943446885543923389288623147960981181280792615559898106745244748422409526560108287208466846632686732414251204834216087632048545714982582661503053861615523515269793272214970544786619263368310598199390881281665350075424289736936779230650593073207551946298440996807296599478310928852416089132510480977188823895336589804636816684123661706272483501493893002927098706940392567336332701508121114709581201716760483970080053736417575147724139909359772722658606125644141914036461100181346549126713948600074766221125682062108456400187986839227095607414259016776206031388218297544675725597369979171256449322455613157577531053596643653079038606409786363995200941431761170941390012587164806521003091189241977341695258206555617244453885456813991568929835791535483455654849014936297304965703189838680825409485568678315447624687015027062818122799036446130940484685436398422706964316156696652078138171397520203694617337515401426033523320378869930786874031500206096563587612219966347827224898213693041740178449419295791975380468674212258914606398260274164467286375214913158261329443235157101578886939912205903556633960829166548021685768039471285428105885344510249203926772707847621510839728110580152034514424273754688767059167739375103565152498271764118947019107060582484703338040372727904837908996946691317924637610774477733009539116951801870793963446846784640896462914390574222658657675139272112579184212522043449155498120179875413090826734819754733124119998597327931059596339029315216726865915657788145731555363467237908141088265554070469579000438015414138984538385282623946230142611736102874485282168712756865909066976589446228118730713375082295395561583459063656359588327502506247562657338108503866668832948283152702686172664080166333683555756958406278497639916857475155399044970588832308396084)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [149014967111889479880485195858765138817074222451008998240040742487643295095164990421002565198977012780,43486615319706200879726026239841331,149835186133683109352124884193934246829081660987593952903700406465047027469864756392211382640360657975,138791064634,138790802491,138791588924,138791851069,138792637502,138793423935,41944676733798531495709248820712512,41944914447302065171209562179834945,139867362370,139865527364,42269195287456958222492404841288773,145239020614,145240331335,145236661320,145238627401,145238758474,147921341749486037917724792143295061688579420441998348099893754034761122990579216182127559684544107595,147921341749497973918298944745206328134397637735562392021827857184438318595565302459390808610465485900,146312434765,146312959054,149014967111877543879911043256853872371256005157444954318106639337966099490178904143739316273055634512,140937827409,140938351698,140939400275,42593713841115384949275560861865044,142011307093,142012093526,142013142103,142013404248,42918232394773811676058716882441305,143087670362,143085311067,143087146076,143086883933,143085048926,143085180000,143086752865,143086818402,143087604835,144159052900,144158790757,144159577190,144160363623,147385390184,147386438761,147386045546,147386569835,147385521261,147387094126,148461098095,44867086978116139380684467528078448,149531694193,149532218482,149533725812,150605436021,150605960310,153389468561443567728656047711089115101962344019231379190958180550786005488577655990186342627101742201,42269848960903835281478738002482298,43243404621879115461828206064211067,44542112777886345611356556604085372,45191149885203199064922868645237885,45515668438861625791706024665814142,44218069680258061298283212308616319,25963197756440607443559670334100608,30830976061325863755319075576124546,2931508511770125558515583161475,3169281252668872081673844429956,30830500683885788332523516058834053,3723878398533908730527935632518,3723878398533872701730916668551,3723878398533908756916214699144,3723869935610413541557664486537,3763492480381300689683561190538,3723878398533908756920510715019,3327718237245794467389037352077,4516285764802221305012859180175,4516285765982939033117443495056,4516285765982939033116906624145,3941811461496542637806823085202,4674761435005335321266384278675,2753282622960706511864854680724,3466384448673483194015612343445,2733473164185317259833700914326,4357848780225334956889704502423,2931567749578026538715247285400,2931509719957967308410813944985,3248480404358026903089242707098,3248480404358026903088705836187,3347527697054273456135469601948,4714380351965818014969986159773,3882383085170482968103345067166,5051104882929962842485103203487,4516285765982939033117445461153,4516266421989107470946063881378,215350837716757361802056456785755215011,215350837716757361802056450171237143716,4120135278462438790265752261799,4120135273887592216790255015080,4833217762395335503445597885609,4833217762395335499047551374506,4120135278462438794663798772907,4437086614293820249297305212076,3169281252668908119269104424109,3149471793893482829642153792686,2931567749578026538715785073840,2931567748397308810611199841458,3248480404358026903089244673203,3248461060364195340917863093428,3248480403177309174984658392245,3248480404357900795702069695670,24014927634359034497631122274653368,3169272794910591342927906903225,329669314667782337311174340452933964986,25962722379003041012127721604519099,26861197825991664506044,24015403004544226530929624579445949,30507200268063640538086415674381502,30506011840789484866328297576567999,38332325361829276280930893311253805996157892414223296017727612565091217526180949373971647731415916366571646325952,168823957093254055133703095283208956804547094123713,30506011848043777960030392737830082,4549711394572603867728902718383357571207632068,354244615838900883189965544579389297862,30506011848043778176203183173145799,5620457541502900817219817707998975871757128906,2896563935180329289225474785376220488996043,28559851377683448706738262461387984,30506011845625926320801142173078737,108163253709872121097190598311940256327146248869082,5796875657428084449431003784232917345688172809172927061581793805472993,7239232804119049745371730425634590856876680098575943128531986326590700,37484418632984506334753980345160942,305740289611161948329642283204863235314,36997244631460116396829827500610803,18290428008262455538416171013772795595525903893372157620015114357982782125946560095931953534047477,305740289611161949215212099532488086775,212690516020761455292052988652118086905,12163081967999850499899420218495009789958786969045993788667,25962752094407951443202838046872828,2700651025758472939899007879572004011414781,1229689589549240580778555012349542761359116946095185673507988044627947448745607163335659091004374300857598,110356576607101797108096338201424233487612941473027,2880193821469335973430541766318724724397316,904041075565377921909525143115272847847696676619228421,2945653665003042088581688901435088437089544,28559851265248772599960081387230474,24015403003335005581428613681812750,4516285765982921018718397142288,285803329859305104825625751834766808337,233962301564951795799655930503409702163,233962301564954213651331188558778078484,265862476172013705378482625205320029461,180786690887019922300633359198328100119,7405832655303098032860191660972618321080153553078332101912,4575714142308980684023291909402,305741587804222453913786439643521488156,341258444614200906683808091031364788934652587824747806,2931567749430452586125570872608,24015571422418008684149211246236963,30506011845625926320820933382346021,233962301564917944548577176378059789606,45191318289781158529746954191279400,2901980534962489597410538748409165874566441,4516285765835455165716335203627,30506011840789484884347094132561196,3723878398533350242383841367342,329669314529129426429441249515931178288,108163253709872121097190618865302575331717933471026,2931530272730134617810258924853,40242836246231619401088478442165584,2931567750906282192812317611345,904041075565377929220279179361894662864181291135735123,3248480403915305045320213468501,329669314667782341886561350289278375311,230707273210608112278853146798142585761664250147020679476033673000758158661012,3248480404358008888690196354454,88431287059663199562113333663126607758584455468439,397739251164516792961963418,2814859607507293618933214021940750292456862,37484418632983473299051651617199519,8438462950027488275032746026440097,1030085803425866628615685379492,11683460271360928952060639893886375,233962301535207383458027994200604153258,52093929536524157818286,19148843016445345784024781799429553,86177519026,354245183993966258135752028319805183412,2814898825899734948486219871193763530479029,218001829662727834747198721987784578486,26449272401930184010181749831210423,7405832655303098032851550218666524904986062293192180733369,289791500574969112473386972039515608506,180791640716103037802978328794078909884,24014917722375353907459193165092286,285803329829580036330057194135986017728,816250613243528440050158342578169425043089145048261116188080739780,41378651200962255659665772335011269,314022468306296709271523406883784689938202680163822025471734144974370493440876698020179080985321423545979539762025927,36997502145959059028320866741261768,329668097554835392536229035534836045258,30506011845625926573000522282571212,9345982295343644568387017619106865258555837456573672069888763448938004954045501831962677406176719,24015403000916416018380011912566224,24015571384941013092152927922165202,30506011845625926320801133582128596,2700651025758472939898859693068292361459158,24014917728420868575359661779752408,354244615769565360657607717522465986010,1390302519468654783146855081195732517401179261766472334729023534933224292844028477596308744255267084433489428346422936050504745082726831299335659,9345982295343644568387017619106865258555837456573672114490253845999251237116938413288197437101548,24016086405474498940258565040117230,230707273210608112278853146798142585761664250147020693983734056394843163301359,2700651024622628291533423876722973665039856,24015403015424706445376282910922225,539746387497260025930386816404320520631783422925687570998591854069,11280538132163766741813152849324060096629971088140556178935,2700651024622568841397317967286723029669370,37484418605178179447921781963691515,1287202962679106736687261877917840783126101621098419708,24014927634359181999515119844038142,186104252313358385261837534523937789439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3698817514116119632770215910536880876168695711220696926193845221470617784058504087263583876744073071020935154102961041519333086956699201684511306318383537499924509600429198644360901302599676408639003475495498315548402221693683655771944885955974816143830544795543307256885937498863718573489474908831407325553794304425962317648400225628537536527701525618548258953664879833498439935892334300492656304508481186508450897908651836574341437182967006325939796300365877180110950260883694944360812726797368738630866213565887352519036539381223304234296922476913816879583941014863109477993377452669617815333544043423400260436970027898823908539084968315751160033643677803228915205606123335994494492187302791016744730790008868745289727817115406829418707063814563074420983458172351569712598261736308039824398133787032765833991735616429248669279197413400568295783871542630499605344766092029013116683526861404365346255853307622798256479099934177040254421815341562843164646309384990952201516381794590198252975722468308054669682700951521399060466101159866296561474516081306062202221447335967293065584363475297357480226924712825152777085025132334040960001104529677309366278725010703611609375090280178543327664794950022245639688447194445816255540305716002762248216176270768411484485989667409393550249933859791523764815107923004819990882623374472468112882650919929744369792817829500543721121069351510517056878698051930536198164937321894661837330799728804931213865571443317995578618483999864202333563004320888193159463821260519120445994062496507072338859727970483698411400550068403860802398240582202718612158346329862927997247155555359567067083994397484289387095385052094075891273136781427836299391678145266470915586786831346374528068670322992772259311376884465360120920009913686754913057350483855796809646415109021364434543099296320301678944055385836432343584202888703311070068214887833156264301933625798995856159624994023747744669547491215490908447879237881639807565364191646031337158760641433632408582040056209288569526820544275883310977121139708907337480774389399148620171024654383036238686799816725883356290990561350070704284158512908787641389563014828441413946241822173243734709296245230383812544289742332017045564532079284481858781154923188644088270883132211924260913998736334236255787413031026806652573968992189439400671990694934666389996799648823702975963880699200710873558038011862402845534096261902663493968960081382648303708262332796211822499443692568093733386257878332206898298610819048531435090057046674398414012938926392151355064595223649946401043872792027506154221008980220479848463488102219625184952121232246106669808250494031836998494175634435922247848359756784555298103611192593472564306006668989871162639576869782669063538811286940388234172845031195600546092780190617384827535020265168958171812764469544832671166958311934506660932535684844553107120988901010254838918102447665054247414402762470325181672624242924734775170167545442676687925346424959903198557145182733419212126971482400710640429843897631212648762360044688818085216989348718275991859393566234218515927048517157402862177539868225881738003396806333049407962513383969182215196606803706547179722684819825593844705801847088446854117103111345799617728352477173814702688437478821059342988152858543124121154264869650668895447954210314728188601513872898317974022384918051843967427777105258678857631582749584662464107316588550242249526488593182632320673741953697959128922958461384763146100065945098827872593398800997545882313959664686051630090710529474627154263616574319945011169016642336389507325765517674838300508738358153488909335183048543289886888018949466697876338255092444420036287562096764405713576026221956754504748429419319777524024866962563454281181118190290699700132321099364151790837911218541640129221006685706916609618777917479900062424240469349557513933413002877671629942758773366415868364625277466498750773685348578019172248405124335048989596370251905476127116824)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9345982295343644568387017619106865258555837456573672069888763449749340963153896153484764750386688,24015571422416532836517127920326149,353584464743682867896637870471059150342,11280538132163766671033091220603819863560642821651993859593,24014917718748576448615305640973834,30506011848043778176200975827375629,24014927625896258540359344638301711,329669314667782341886993695853505943057,9345982295343644568387017619106865258555837456573672114490253181385253344659001925355870277965334,9345982295343644568387017619106865258555837456573672114490246534920666728693015164321525863126551,2700651025758472939898860269590617316038170,329669314667782337606862684192157210141,354245183993957794326849152608494523935,180789044280397931634582743388680099361,24014897915335315691232747059418660,37321971167507476194809173950993958,348267877318712142683245419468543039016,305741993452420571576293064305409398316,32689002921395632641715080909346901385372881898038893614646134302807529007,351586159847331051444157930458828609073,198366282252089662329722075655828953714342849573573135757428325776956631780186532135298428608387271608646853787271529617560203387406372673083,38332820811293501266294628777149961002775764385697086524323884882506755627177378604079654692174358018748571555388,9345982295343644568387017619106865258555837456573672069888763449749340963153896153484764750386750,180786691055417244786286724494137726527,9913353851760136442423825017727571234756931727194751020409361448814643980792175607295429677520452,359053624936848659371365959,41468604950067456087628,290171713515854897273673293,233962301564917944991317048532981880399,455767690506018993347860050,2703702151933648721566110946899,40242836246227044608562604036068948,24015403004542750683273349849847381,2693930422095688636439908980312,196739779833645886687998519554443843163,2931567749135250637747737106012,1140866979412065987351930861707381013007304377023153317954807209591493983218850018262677296734,3723874771756449886640411514465,14901746715724326373805778424068307371536807446786378850761559969470234716387626807983173415103295496538142027396858773744278004742329974,22068687851210498055109441380161166,5431631920919293963971028103140108122228368642884175448114076874810406730902038280070013703547694651571017385,233962301564951795799818071074105235214,4679238932488898705848686698970653360111618886131055260601432324861515032756551348746172960794513568497243920,223319390613647755483963414978244155153,30506011848043777960050183677712146,663041005971593501461307141496595229764205156601900534807735064831390019897686368075908158502972579485461,30506011845625926320820924791428886,2931588303825807262225699215128,24015403025095965428340726094665498,40242836246231619959596413208762140,249905249039367588420165059879319672605,269412849394183482057630422354510742272736904391792415,2901971893276794588750624522022908462208801,28559851261621995177147189905332006,26286993318060046896767398479763239,4679238935770175327262071937408911864765367726345617189664015205699611514426385421627398404713856978340910889,204715715923878001794837172006498735914,233962301564954213651349200745378912185,30506011840789780536695022758959034,3169277634155644630609611986875,227315350190566762419493051415436924861,329668097535028352350492895297073059774,2896650335486922270927977336381814061733823,119857585710319015125355296985217002404918193133504,25962722379007763540757770020624322,1595459957349382108992000183049648198050710214917855171,24015571384941455868053897580419013,25962722349988821341376621411342278,3169277630613869768457377847240,30505942510100885079679265815664585,354244615838900884223001227105633671114,12163171762661072547773828258388825762527444209142890665932,28559851265248772599962280142051278,126832664776049120437671204038144236793687559766505601938473237692832499873936372314249170,186104251986504737746952892914336012243,108524213413721979672592350405842613943800015460316,30505942510100884917547477791119325,30506001937267399876005604162312158,81210194753619036643518015568348385599464905484899598389710444356289872095134116844859438329292232681,305741587804222453913786512211288922090,200727545010051708318298544116743772139,147720483716728334263312745985510238096075964649389056454643084366311007888692243389847539,1140866979412065987351930861707381013007304377023153328843843113320801643260200847657270351860,149014967111889480305510720419500517446569271149000811852439062390828644515111189673587737413065742326,8440646110385587369989216815266726211132145956122695273993798176302534518716110768934513672949387839322298359,303082807254484881893733984622384093176,1426203646406363384273394833401,32291319492581300620417374741436410,23853123972658047252902510973786107,26286993318060046896774012997834748,3169277634155644652601455581181,24016086405474351366305971874011134,3169281252668745956693143197695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 936732878609087457753142221780226952254178854231322393713920200160370168808588837798066373706312648549549943855067370953055704489844309279305595052887679283478817765322753767638317864747502724654077271906690150990879892588725114351724954251483706574002595999246726524141352349416350891605272718773040178068992347455150004160701441797279662692506699580203845331449000527942728145984014731636128188810420166558376281683273946223187119664327173916467047853385156161316711673145282699684132292910248049963389919029797642384184569941794441278232127136944261173832567192959593356618681658516352145187605262676818168062092130147876993762380351582984009411883993720015022423947232548112008412326473585684273955909281433905868601844846480908468456115196509494745165520621199793258996489071273304281783595377946358139330017780412330000687437504729937073180619409805946760653487269819022911465302333460875477331822850581335141620049739295059233912570393192803846336663568900646070326368517014420528131320404135550417851057675391433360825888571792332112432039068888317466793665050152683998064549945371554949094965090562426794427762027923867855668075886252298587905012991238078571253900569166027393722057820594286142539102914874302699376194979168387118903519784043152360256975307913344949094493092261871954266182460182594401283811477248507079748741389885803302146629122207530522217294941689308455401088713411399590987251996076164833529292940516110000826493376078730781444969695001020039370359259337143726470595613814102916816037371173553172220312195291546604729279175736150139886328665740855833539143504988646736684892272756439321852470869262020645694054738840309968118494452212681895594012380762777400198513599826723352511679215728665915919596879030041988602988327918016104848033276879721957711342899882004426519592977681193083292942712917982960185735742191243513974046685539998663488938884218423031702248520472702102182849741961576822082441232643454134619311046479626655370295122845765842087460901176764583990125204847601629245094494086232514897703234250819820862942738938951675261123855903285210644858371715193990084756823939436513266525663913858111002908124930809378658565177601683472445560629584790126620752166921488755929718175047172449837574291123403632481398191678575175179746773827387513118204407271185201304506051627478103311572069563058672523559019630779814982448378490635145977228623628821163638877503177743333867140500642403476997647095234591633754015693552256069687975007675551324102574480957190536774035826990997043935011124080709397968715180780535572315010225117678768968018047773548007156125972206462804610963297824258540053606624014185786118783419884074085679594265339239956135420609907412586931197992884747838717185601740828645384820564078056706644193865600773723180412868236009438167099117006446581737583620179365655896474217630458709218290950403613587124370968695040077875983796071517146333271485101702754528411116031989486775626796928455166740273444560608173317102970860656660541078820865319829286595212131088406089249681518760629112802692238504099384025827039959742621204529554719456990798981903734241733826079103459953670914054288349850821882155919319950539080072388702105118201425)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9345982295343644568387017619106865258555837456573672114490253845999251237116938413292598167967744,9345982295343644568387017619106865258555837456573672114490253845999251237116938377259400418138113,9345982295343644568387017619106865258555837456573672114490253845999251231071571409423306162542594,9345982295343644568387017619106865258555837456573671579163471412771011023527496746382683891931139,9345982295343644568387017619106865258555837456573672114490251852157257559743129057577607016585220,3723874771756449871246443419653,5556111869978225804651614345222,5516497788721093635854842370055,5397713584015876623325587445769,22068687852418981315028874801879052,28559851261621995051026607250610189,2931508511032147689380639905806,3723874771756197669658719721487,3723877189607836898917606004752,9345982295343644568387017619106865258555837456573671980685782655464589120181809699499740716177427,1140866979412065987351930861707381013007304377023153334288361065185455472542916427416053323796,22068687872975737888951016173574167,80937622799266784846350969420971097383325824780505436377897346781175539538291792978016117233641691161,110356576607101797108096330946540970069349691234330,32887310717063413337113088666322112093838343510043,904032306555553959089378864863612351303845885512194076,48552154674371923908639,43829788191502278694944,55635704398676391729185,330041766593454182076880930,27422946905149825990960749471701027,110355506171332270396523925940045996997198638979108,107872386159347065404812297706829627713147262336835170689194021,40323965901572368797620515268139050,108524213413721982187621044777635611778373124200498,5278814491212348181706250033203,147921341749486037917724792143295061688579420392955495444490387005950552573487952164008551652507359284,981873342138933371906910622617085846730924689570502709,388070205934956382462777404,30506011840789337598651277476894782,9345982295343644568387017619106865258555837456573672114490251852157257559743128985498021940795460,2901971893439123215611988925883110001842246,9345982295343644568387017619106865258555837456573671579256041509178071826134885955702567680972874,25962722379007763540733579691071563,8511596051213470917847382500895661745807305819225917792803958807126101506295423495192801645271116,1110983119115099470177266511058963298033971367501637199582245238918056182449328251161045537195539952670797,8511596051213470947484731248006071314578449923349946073665837470783665191134908159699740421888078,10385623761770341198625959405951056,1053713460474265207640304190184732580617089451913910353,1039013189845394374722643152573265025181092668187332826312925345118263830863850945388220618834,8043506418802142182666729138110498995158386073988648507475,8511596051213470947481111088676942446474011462328354221395768046204324282495610886403746443663444,39593719909542588390183142310385750,9345982295343644568387017619106865258555837456573672114490265145248551418010252381141499876841562,627198254804624476604223064766246422102748532279308467911918874731088533267070365438313025783775908436059,8511596051213470917847384599147890677400840046872499094638972383781856917377855758325900485171292,8511596058176178463955259333209170815085859011894097997736837623860273391345008206727159312652381,8511596051213471006786565966908025739812563500862502374500451538669136559274198016108576874010718,1039013190695408394803433548797138969289662151457116248077692370594358840923984214605766432863,8511596058176178463955256572389292591598201190510953917307380611898056651905466647991734988019808,8511596058176178463955258670641521523191735418157535219142394188553812062987898911124833827919969,8511596051213470917841954746712662549146825929303635547123336776594899604856073920942430717319266,8511596051213470991954321931886138845784311650344947713596577048227305012083079288591078616307813,8511596055192239045494729787170778066055358278826225158662915018836114677268195169500285093648486,1039013189845394374722643152573265025082989008329089909864579286208344819531257598769685960807,1039013190452515497725527909040149362592397839917994518964026122469094087423609127432739723369,1039013190452559961887795038459192013850641176074610174638137728445685239135868166074521458794,8511596051213470858552786554418104361171494975656040990084419822992371100192186368326462880192619,1110983392654980002994249755164047031402232834133072245276387455455176686584777421283557774746734613862508,9101173711790894884139085773086586523750885725368307711205311337594769344418092412228468237098828264376473709,8367254154673771582427925914777257498352246205464771447466561699984414008289290288845223870012906142242543728,9101175952629596184534364732340867665359169946153446225232483781692461426787647793808901560236114649674782834,9101173711790894884139085773086581095996702726171647231315389055349088722387561210327028887524577893448521843,69726994888208894213369202045745516198189145912128306860727793859977606449033683970663913767229823093,68544546035089997627201163855540616956023998336088120761968952035467598228737275737555387190964047366058808547446,40888108580341509579624531982073419273410473463766901349301321812967028844734660069829918209363978034909632632951,1110983392654980002994553319448536248230736962035803785305405014572277539392796245146718364751352704374905,8477342088241495263769863327986330073177012837318649550284852101152892195884289192099239314242755869974567035,1110983392654980002994249755186663446853966688021998254178018004299326479149888092836836002367865381558396,17789806046718492237854837801308375961594653771514815095687150708079469913219723659807543940716775,2052702877929124645903210152585007542147308,82523071487756025043775544709125219459126223366456339078538644395587581413799952296051939184010675255766790805742,10073617124970217900845539043663719701300754476310365380753274078391095011029286883628918354225001854746597615,4516285765540217175348414257412,30830530399284353119661683441015045,30830500683885788332508126117271815,23853292332503390064619897254680841,24015403004543193477223899436587275,343610791872621557239770770623390914828,9345982295343644568387017619106865258555837456573672114490251852157257559743129111620801739725069,3169272794910591327533938546959,877108569188086326858592598543887985618277684290802119848149227795,33752148201164298551842643976755477,23728934877907250036687133182407866278515841337,81210194753619036643518015568348385599464905484899597293182694053516292191612974768181771289470540177,343610791872621556206735088097146542494,329668097535028352202810854116779628966,1110983119115099470177266511041774747179698285588636359661657224643425844296344463562031480184615888591272,4516285765835365080527230212522,36997412993724048735553802916239787,329669233399488593970904145081876879788,359576863403677153798818078271645522349,2700650360008570948939381839642366060173742,25962752021863252519119547878775216,5492981880016782069808270800883720050910052896136587483584,348930787247542048228223717425398520257,1317147670172590514522578870100547730389442325921798594,180786690877116401986188154424785017283,627198254804624476604223064766246422102748532279308467911919276144502106818286913081241933454283016083908,1481023850745019897055898432343699773168069,42269215117469833962630544577698249,69726093695327908937778766746107345998673259877794700889678856500489741637086042907974898760582011340,573444380992426457156681930465975657353172805119219834527070329204952115993281663134020463738264653765069,169496124042945989665097755756622125521,678712383874713973447044237219320640499546378715705407214618624053255746304233880267626020191745679137236,571203541823821860264391622153804894061043268448483619862065943124562542629870261686439308672039689230805,4679299417081505885355381186939035654445432696182690934548458362129077948307006007525729458057925466605590998,4679299417081505885361349430026370386475498080559560314039458831389928443192451809963274198066629343088581079,4679299417081505885361349065775953094151297283160452784629663835938646120916291575248447372022075867111987672,4679299417081505885361349429922612531562372087301733440093829605771326795393548991979214045312651649563597273,4660468099328200763586421418424169412716868121656121007255977151047016706914848720361991255464922170047925289378037995994,571203541823821860264391577683310247051458496359998838283246707508162728737491452188819213007965158218203,563979546506720717335901166481568892998190325116175387192135849962594092665932145552860650928707243871188588135815644,4679299417081505885361349369317967504421464614326375725804492998814714722813091770844136393725870430425815517,4679299418448537588350732186338252157250119947606756987324969166816258737856239782575934288166781618214771166,4679299417081505885361349430063423855031439263095102857602738384923422702150589749621272059650379860009916895,33752148236223147374716684792764896,196739779833645886687998519554444138977,1486468365370321746775119793369729260952034,2332272365078760568650063032623286636505284394936688860052414529640937,16815703876996580739945405455302284090326227439,82523071487760126339194430936000858393133902142231704482823111572089055735423018541784240242106152411650460850674,356903071761135192403415331643026676212,4679299417081505885355381186976089123001373878718233478111737915662572207265143947183727319641675983526926838,467937156403009172342026432468904029112596952640355236305357690180644416295906332244371863985095832004607288134441465,1110983392654980002994249755186664661655683536496252081976384317860374817902797200303761714655991406107130,4679299417081505885354883499348450720565950523278212263061713835593688608226576197751421982793986586861214203,886073374391272427328570684649744656301828423364942333,8367254154673604696214052705081190433663747558878953308448263035641086309324028975032245392020564475342068222,30506011840787713978833449515784703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2706073340159169095364270635303232881323331611002022022504416656826947175408397822996724587005640761827056835956423582482753911707368346828513117134581030783871766491532502801775333278028376598055349552101805336483595793127113051904125600148695785525358197882434657014207757075093589660164639737857419514744893395000506620520242610142786496291328928956338364996357786501467245276350948747737393092610173976315239793317589418995134622069100601035017400334624509002450150442148717929882285458399138544536779867693532224611935153517179971237400790907352210306052389798127710103366989288891139953313951408839196018195652009055168797226641388242871209877482545555256609983079660358585414832058077698718798985329774777546446886571065181608510354598240538755413589546928044835453914081960100141063734270604569258514368390674084485502563231831688466844993062894752557134707376347324437813445776100284109926256330071612851731107666850272955861292657268101140836380760227938435266011612609102339556628505964063230179063017351749377415458844017738067046969117688402639752352595800483661375238355346504001780066556477026542508713301471309417246271934892186165432468022594953904135791683392974845888307224021566577282019146109330223550473648258955238059044639470124379773953391074666335926462229485862356089030791859291023006832379416710608732906283729121804736698302311358384076123627549580757530506875948116935598839755498958303613833948823994368594864427406031257212581821136005518353497883842856762604097961157047571325057713665360864349069829177343841159650531025042543167929730699077761831525265083057934667644878578710326514445143926181928906743399816416897383902979499218657286733303537417940800641960820902007887508832702984443234160586493683489213756021321769922960498970400477401596117935273242688584393388193495109440758813086565949075461307224779237421648257522126335187201325711093975185939874997549722114581886390518286246999629194032950112062602591290942043118492838015425483403987066241908736460711173303081913094031783432849506498846993031593647493415867767789088332323864584089942833120035795428198443054842134447423741739151259451400565658202733624292284182701294544646289409684507100423795334245322533864933810072210728619837290560028310285712810671175438271912558909560413329829725218962649484881635648996591653007417629451262802353203539136687014143332885635828825042205537870798228195506002591048974912736645542110936153668664369065849965864183171793208450473064754817550780874202648902547525075187335737894124795825184367982526779250860927554169386078453772503406182854045538876861766655867367915792962700470068114267249478659481988838255153064310604238584113710990949648368495489601832538922747090444504486274054611640277860391720334515250339354713128601623688003578986854222689542905557916485283430895548118006729435394486673581467737362484309929740808207662345455758109930433108873781224098321359850115126835692572466650390069235702693393831191815830453593840938902809386010380016062417243513419180865102899051292885254483363960848088058476221889044099776930445146796004824786161966647990864466502727192192107874276172058127459962798965527201974551243847604694900422466366376053385342052193937783269800741191496042918996381248477364416096277478003925956365364736799046949092667318458286346699851370121434744686644073684617566470218168092354136838905545274906145183291757138423088913325270045497836707523241478124516556610508491146905262551132325511034851238082814876791372615097800274)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [627198254804624476604223064766246422102748532279308464918763521466510321044453797204537414090608940784128,1121691655155487109062509038748697507699202,40288013329350044785155,30506011845625926320794537317669396,69726994851540754426805611604770893795143160197714770485466741349102164558955229260019743881684949526,1140866979412065987351930861707381013007304377023153328843843113320801643260200847657270352408,290171713678017475651082778,1110983119115099470177266511058964512822208242642315707483278044935594705865418786416700963243114172095003,1039013190634603641138361910206836151663597631754198741503990601625068504854679738722948323868,36997412994933269703073627549964829,9345982295343644568387017619106865258555837456573671980685782654815512387902628777398028401220128,9913353851760136531352149551986409320059448213867064251720709672837933172203994410866003566238242,66506041340474474106591764551412207558193817623076,42269215117471162128203851665414694,3723878398533656491556548155959,37970849813664483375029323817425465,108163253709872122476632163653090489304813134191162,2693930422687587763454357314107,289791500822561956476607513468725762620,308697191790238829492799914269261356762862569002996543384085353636670649446310311735243482698691293786423662666279730684679526975,107677697782156332955455546982673157297491663838976164132887106,47371563053654512605770,696967412583814226732186496665067318254158,576292673443111908133731264076795205538680353189937234342894078794400866379903011328866028437492204391698638718474831,2941454345225658593522458630740,2700651025758472939902402098495965078395480,388071239078751689385286234,9345982295343644568387017619106865258555837456573672114539267800008289872537394362018053388081757,700482399175885653210298252422379993181732085902187103,1307903929471493873565708336401366133183039844940284306695660433955069526399333527776774953580,2052652361666616801837239256099342342265455,4679238935770175327262071937408911864765367726347224348387632080663149080120698493874443048806073365614926448,13167719555614527817531649824205329782929833043260092815985,15745268107467110829151690978215162738039167605,28640545140307069604022170619484793,616653219139369794243153801460091101768570294803470980,2341312180296284739086411122333524329667212,16514582952214930384356338922772612851933029711892274052749160869323279016911893011100,180786690877116401986188172019386981080,21054386332405059184725777192904591773205273306,3179084428597937832759425866478,135618056532604915489559091529828348307964950792709039082496900526348387413352672543183388584968297346,4242378718261098697737455650577043979572700360969132546954,10073617124970217900845539043693370617776781921133790272750381606170053060149487670875178520092403172326349802,29089035098830401641121909763013040066551214291368167489098665131394140274153532218590624010308634718953026017700622161255413,12177252340817508617384373940791677836912237559,17363644242920512623127253035293689,80719390784184899503830164335052238357655171843375767220763588868134804260737754112497514203407402390599046896634,571203541823821856285380623820654444554734401560906557406460266916004722386711815288800921336486232693755,571203541823821850813671496951142782541441905598124136545099541364975812245825439424726655711547408620540,28559851261625537006045940329487357,15745447795833896615122596949985650812838321151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 57068045075605605321607168417451133609776215658994650488121558240623489771508705542828680696192354963917560754908199113794650782901301939505140468055991852601966222744343501837398228027260944034017052140553097087754829141604119147711330822995775536999359878325046746375297132634701789377982791127419637777879688352409136299801214043725369629560735622988110570676136160248543218849257247350134249247843964043497589296064447645422063607307049012490113497836103473992030847291567107136790732142985724415125767961604907124210999602743367714771332458474558354683353120166975603812214458069723395739393588220792739989504704005658859841772896548152817128466179827156666650132425048963291340808245945402493101330273233271326578722054281850415351501367115507790368853614973561983324585244755263279706928448423752181556127940670488428096546908374252983081916699222275356997399185125921894528893981347406504042097912275034887611905191374474256109693947548062501490067424349813678909651553338388239267704948148242878819344067378565560566478984727927358338100244972336295214301626159441037698736304626643827685848755100452358624066174331284676627633878239989711454503991917134043826433631790041225867311591386758970248105640173403759378681785826859166915190423426754255508309389676825890442157550068353573345740371288342942161535345298483924363544957439590113033570544064723441846679645529508603963501784206603467649540668478432557998780273605729694089582065547096963176959146892659016350813618294886602573994079051152078051157158025653180164568778819413145846993415086281200331098070330475414596710630793026081576974819624640229320591477215886954897538310381120174207816894551510248605979067480349906166999835549287876737478896976656145974747559717173805469242136837395547337128885641781558165261897145074690980210262315419344182014913122298443203715306639805834862073837035129432815481211059497588028053371163321275209200208164204765964202409815945837078259120264027793472112835978887575506940943432180910770853446806431293428179132539992504535007375525755699477400568808976836812726979237826080378074170057021242827325639207720593700132918454485145002063432512667686698616291578714152918759998927748529884501156452375741028737688934609658491258416806849244797747190085162520114429555012886280157992307790573792272496916835706567457427013333453726770944366032695770803289948190722035642447997916325333404753721470178822358029435061705317227221155200522627492429786034043005898451778055219323972921555079758502375781966819223989546078645612115038296210441942961987609581683998082662848017113191341906101605393331246525961207265808909342066450424660287003786116638717337863187157103019678148282784773003158425126588234336798409478039177121764734672815892974638905818962175088845452303104928399558665688252554024139517649046195423129280275921938769265009440648610562112417646569453520766700432388014765154624946714826018194838152895764930183716545601986724415380865792754306894364308159052735977978191512001685505894255041155273921729904031367112228792234654517454860520934632345387947838)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [16714607140442904078748828591725576,233962301564917944548577174166419577868,13247584645229734153758707199827817894684761106,4679299414620748622245406354324974507613524224782388541764901169927511165443258345248141200437586040853732537,571203542124207261395920510569440979883801990420673610430454335688481837241512920899130521624630572195007,362234183431755165196939044925820280004,69726994908579253976706652214718784845775818979575494180763594012565095225898377959697467254530743597,571203542291081248577180798595815304455606635188697096656114695385300580303480775556747127281978397793583,38332820835930419923691775284661983456263234311318903565970395740118270119611034778869306258288791511783050419589,37682762693104385052869964642803431096160117635771686016064995351091046720914230691418050145230920633104361985053099926068667,11388916193526197421810901653672818827711787504689187750210191716742133944361054636591714167682902059572557657665950757122052751921783398790712106495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19064650481451883771797353687851503339186667103298277024308375265682708976066837087677937879667811367666688415985710296779114005699342470030162008652732583288482991364249127772080857418350069666873281203146418534433473171514585712771366175973119586272706087805255471712075760869650182070522911803920460649026179683420876704669067921137215138087058744115570012840973073526569114546088618430292654638137924973865279169603338966114758506543870785374380600530275226113240426734486953104055730158832340198011433869187074560301468086366719922016338768084735206043878284574794501786094185450297127029271222044642004550013164512866781813809494460184845091419821313237758400661668572538523835200186318712527422994297743174414532823778158302334803324390251845116816531361146928014252798222251847670005145085042767841136087967496952405358221697865644337523404102796269435451710932403990692021618660848565355648086625429740022269432357058618194621107273849941636261982208266131761127352850932021778388659005819063730628794357337312774365571605801044496449153371514078615742694361421826195675957945113482404424391305801366168938979531941725639124415986974152356470707890971531996903000070128373573792814184491625957283014269305197414290021659463601023149616490099652312116307179492516158678023557659215360760676430433995620479114276590949952208628318013197840721317258778027398203676264804247312161877460970478061914203130455206597507525065641104147776197312633101076676108356497085436211029087231673585055895429583728767658507284654818167048511531046728146590206858661053582014385414078579967324134262647750021732321262833815500021164376507365495694670356779196983886018036501421979900550491370092300942830073571086394837911706586436257204887808730426255694563584423640591790689688097704732506084539395554694213838613866555316626089999800994896817572607724886757761688068327059021569160471481156444613063436449776523141513629017712922470566937120160407512384292696797801115789524606676667993639947423134782932685313684432922836359319774192894674356717817095137636062679742126565202735214067438216971596586060482459435233851127142990672326755708074816689650245156817975688919853726314552477441376707602229710595676561050157967390549995291012214429511849797787179414319014507431379743192828882327606876783704902094788941730094188145533109089936050207049314660585860789831744512126108109361935863218935147928697441528183162089426861941112996905291664651016667717157833275329707294137749213491566528099729804131590803557353764880004166996412643755148099459639206847784045139762498519416772841411691427341545444965256780915287469833837125641828353086882934542801395356864032408126581557443703119697443527762385040111031360768162530967630748944436956290200756196738725675297669429887123154890758185173493551214421930624396116805283489749936097445518428869280043417762006995886172002)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69726994851540753273153258905168796696953357616958512761852971358029273866620078091522738063319080605,250574081778457597195904783995239505566,3169281252668854067275066941087,135618056532604915793123353398654103483167002686590984959113182972057915195658075958274748521941933728,85508105368150104151647735891403807691071281012389,1889953982141301655788364978570384062559553537204393604357419604634300070433496743,82850632797206295586797392238686601623479782558069507716628250006500945593776131247685548133314567849,1819060878384317184302463186531775802189551690281540387055854488460722011277786475583883027448555174827786813350253210488359987814058,8511596051213470717727892705880187086082398665012055226902611224854766553983195776286469012954944,38133366580812942061629491401924417,8386827364323144773689526263176858012998287635863669153605,696978715322154366013312344543984573587271,612000741209937817113281459475853203464561345524754830879769396982375785224918372324719831279071521966501504592486221,44542469366282470133262180394639182,30505942510100884899464909291298639,571203542291101620429945969650112681383842790115469653026012863407956373087289987990651391419096328413010,103084070384453760808143153225963556095555315944429801459900760931478269210116919360791693890716540757,571203542291101620429946028935662370889734846983813977474221684282188521895258785864340960387652101709655,89959197652751084341008024476818871060877583208472448135413526788575824070856199902272526338786172764,16588313325583431681356937132429179553265924030190681642476294440587605140316152818297793048321886,22554980399532217126999318346276703,26449440761774346104072076018163553,3228691499240032483407235751778,30506011845625926320794541882089315,20892646864586795759316194190902671780450075600534528195665767,24015393153007870083274670648598377,1140866979412065987351930861707381013007304377023153334288360821796540229460831174986746142570,1039013189845394374722643152573265024837765773624539922486118528108102908245519876311461502829,2824649826625532195321943371190022457375658080051270996134582037294116778871844802674134436425315376241711900165713010545,14318020388172696730525442357800960131483148150,24461895495065823693416188340583718496108348927764790421043133226487160716032886729639263205802438043532839817896010344144761,19428578876239432010850407433213759450486627944058599606122467009293293744843105869739,8511596051213470717728798656793536980769454428066678944082170423636478512810910609478234006462384,467937156403020371065737341862803195850909590756979662905025982406986844999229448080141658768074071452176247649574834,4679299418448537588347250195041737742637563501279751359863065377062861651741953028334656290365666331589713843,249905248999732954981413646404211711924,2595457131072612337066141296159245991758157747242326061700040462226611143354591781751052554596617027052784590624359650719981721722806,5538029581334096749843327476944844270488621261076866798705470731262048330979259067886515260873441310395173973791086845880,16950308711590272831140363584301844052973494202,18290428008263427184119562704664429215027871837861719183962668619042435424989556253082249873956795,24015403004543045903271312713064380,196739780002063761798353350045605306302,26611719848063515574542745813032896,4679299418448837973751864140192911327179138781418478644759618455224289082831459627600070830814979155015344066,139265988697761961346671247767014283814368210085834146587383192544043169253194452260986824,8386743555976108187566702747909014020436760605295679053769,40242836246230291163457577316523979,2700651025758472938690081951870983779819468,2700650360008570947729570576312198826991565,26611551472500956498200073198608335,265862394982954168886102676221156925392,343615579333458902830439810956124037073,22799647050246374306324046809145300,2941399937660583611450930601946,233962301564917945138836955728106528732,5516518345920857878089835913184,24096463359421587035885299504324578,18323973918710024800923986345950603723641387215556878246673566492835978622762521368850101566545895,108524213413733280138807388494685556780353775050729,197398795817199367060891443150150803443,16555109654589660599345779687688094519402265347756226321374296334492917727255075213007872342466558,3169321156076455417916677201919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 562094857398653407030005476035066317421715355306591482333215367115607387821215119484151498313411395730598451583535905547296685871021476291471713927436217876021093497408344132689943176182130603477523431191672820795707489686849765597736402234749622964127348969246405582161849781978223207528708497851827471491002630734412085289322698737743047118668623845006293789091955844410939697735500756663792912181206395450197199547370890877552638730774809726414766089938031297871745186811165105128310820097389763257892707174643906083166405506307827765793994885939324165061523270213023560569937727931267401791848853384914394396419524265166967240093527722694536862769796919418417630646764727564082659316394560947072448722156972136834058837499171115586651050152189483210749929701382504350766416670851949352428888693510501910272681069488516913952443491478962901130722706000223745910782127531028104749606099610506962508476692024123368003058660659222769627160785092284951357144504284155303035092462378323379132816917534388122840068743060684137776458621165657516009144023612584214549136796524218477957837318317111167161328920591112656167584707832376439691118829896031534399611881922372400002477690398334111689353976499300976945750146674241509843758194781995031326270125890331866947511347478714767883902279482342520270199374807068048567865384245374571303985732513711856410416464432148582253612460897908615984996699836349403997981719151849308529216492238789824625200331484631031842111386051067420751892171922530734155090053126405754498637487813828435367162247228295390286508610778145836284391434145062779658717688470544679859697229789997444028715333202392888345289544008485536422953680257240909243036024599518511502268215115526805384082988042751804882219624736430996194170044278394438453895678315792037702330117093752457602819948542929241584164773888065712712081150688026700628961083434129917216045133980216700399988209637981874091895022385191467532682577514650697768787148038371346668413896591399310958163294281818320783800970322360572723546458841585768230564851121114689906306564737453629632178227368228993140009781813248433679197558054179403093238084990967235613325131034096606553144580828546376198807545051773258670692277491414326141633952841309701339671661882902921110631675044809118270817651091919897271474721333200361665337999793718875542232158491693484836805548038148059920500385130439865956297734218114136971605118056403085017435814212640442016338479810441339804485724684555045654589020680490249916316571264971695150310430968086532861724360378967291785605044382168654428695181232825872736695554932934385264925270273405967449649078147526671792029479920187101188056386172692301593211860866865949208001156164187683337273926816157955027763705421234819076596255684419363834468178003953640886793718473413140962088417978471797610908619643638011109172145707946479985421768971232391555028095220348443033684683043737721869783682462488721438015571525859723934333269342848950944349087928133104431608783681799312803282699042841162877356876607970728643193028020820121744522080199702470325803663880267572116671243677790393221019373)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1110983119115099467690467974052690217039115076286912598068975767695469303165284612672789418545174236209313,2989205154129295549692644940396982658408611,353595011656118440685056017081438380432,1140866979412065987351930861707381013007304377023153268940853443941767761215942510881661886867,4679299414620748524453753164640300853487292072251137301034856367440745443139135984640168716181198804288119188,4679299414620748524453753164640300853487292072251137301019889858986918137792414866185313826341474585570025877,571203541823821841363983540605505475279210458038468908817731490166106621476915595227931583644698958471574,4679299414620748524453753164640300853487292072251137301034856367440745437821980572967553369929870511855214999,4679299414620748524453753164640300853487292072251137301019889858986918142444875150327056629459203558857613720,571203541823821841363983540605505475279210458038468908817731490166106621233556395381200388000215250084249,2743954517935371439933719887848615532034304511936675475061200226367455821506685631249960834084905594204765069850645209498,3046561925523681040284022949241407769875167565942211499476365289425760854857318151513491805725790207067284540243052700059,2743954517935371439933719887848615532034304511936675475061200226367455821506685631261260164514724902125486678737835631004,571203541823821841363983540605505475279210458038468908815904523802125329498189018949155685688098827641245,571203541823821841363983540605505475279210458038468908817731490166106621395805768690099630498974546370974,69726994851540752119626897046570492587794245366024036720691470190689127116192688806300829439865495967,4679299414620748524453753164640300853487292072251137301034856367440745442474521986747710779729295274147946912,571203541823821841363983540605505475279210458038468908817731490166106621395785956811701552441626225385889,571203541823821841363983540605505475279210458038468908817731490166106620584449952539748505241796212793762,4679299414620748524453753164640300853487292072251137301019889858986901804238802661139066256158715756589195683,4679299414620748524453753164640300853487292072251137301019889858986918137792414866185312498139872480658039204,4679299414620748524453753164640300853487292072251137301019889858986912693274544131167479232506924314554114469,4679299414620748524453753164640300853487292072251137301034856367440745442474440857109294844845997381036122534,2824649826625587333360467361973709653107011473516368196917034285413453790134571239056818398395781966622783295142018261415,571203541823821841363983540605505475279210458038468908817731490166106621233526679982488189050050899452328,4679299414620748524453753164640300853487292072251137301034856367440745454438141856280855882635429342122975657,42090562382721712192303946047629559831425718568509343220375689066224626540844429820669267679731356810591929999786,4679299414620748524453753164640300853487292072251137301034856367440745443138892556093917054053727559200383403,4679299414620748524453753164640300853487292072251137301034856367440745442474440857109294844845997383452041645,4679299414620748524453753164640300853487292072251137301034856367440745443139135984640167387979596699376132526,56670314736581668871041841592497764097373955832132192977726551417496580168755919037691911061704000919013377024431,1552867664385147857097607308665917052402447240582345155386003235988673774980509556577251610786150580020599835719877607942946604294576,4679299414620748524453753164640300853487292072251137301031863212087491753962654838102765768556943454440104369,571203541823821841363983540605505475279210458038468908817366114756773895747384485896527079290469089386930,44045426392708423376743270245825013612825936089791481828926981810359189341785706983607388630677357669627307588544565954585011,4679299414620748524453753164640300853487292072251137301034856367440745443139054855001754109499503015282975156,4679299414620748524453753164640300853487292072251137301034856367440745441145293990962793578623886109760922037,4679299414620748524453753164640300853487292072251137301034856367440745454438141876092732952349750599021076918,200727545010089185166370624409654501815,81757177277072145103562739208472830394,9345982295343644568387017619106865258555837456573671980685782654815512387902628831441223124361659,1140866979412065987351930861707381013007304377023153334288360172719807950279909073275236491709,30506011845625926194667358667448777,2923872924840597328651607569360796778832330,3793024314327186247323410637805445871775894422704435263009692247563906706977858102181383346607043907590832728000421798375,30505942512518736718875538816246260,8511596051213470717727892705880187086082398665012055226902611224854766553983195776286468744520181,289791906470754029510015992413751484918,1039013189845394374722643152573265025156542805787604397815260159284029120359276828159968911863,571203541823821841363983540605505475279210458038468908817731490166106621476915595226308108025630816313849,571203541823821841364408588359432473522225331674853949985069654085320078491009945877618446608751814353407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1391075120065115864884095189161775345405775033488482678571435369369154554904528524286074661594417875911189423176918528143894824481913295401709239835178558727750696198829364588533416054328019060728938090644205773477464233517526024567194502122943250481553364761840985725924301579099697726311756019230223121174644501893547763139132076203549115185828334984833286943695753619433941409624978079205915754888617430262045419122611453267043236381877949159548765262207346149774297975804191418323150068917287012723551537296912757140133166211846988470371710441685109794274734442472846181319340927579998117745809618855028690596781289546848411538150406323237100343643740062932918696025365659700850704944011145370419105423498688090843722026865930081489131389294253812710180026002918302342124516188777668167175137166606774203262228971273423979192547235988332510858041754874115790471931047069193131744875105472654326232773534715748954577639109166898661468631049524087163322588630742697448607020938791771727762477710094501197906946267114792080058073481126924356910830719250820406441671810969814416662936554638492721393342798740182468343226607527870905494580266983263795193445852698295913570484760192703174501156177443497860800079860726343718594545507303705375828645860820766587297794952413325216093754310357917214667757466704325529566978328515430428390524158058929921693358652509518831819951807741610305065168282414791351086771524137800006775799774550072797041335776796315508253880357453019449294745359360859995372759933947043879514221920055765297471945696309865099877724063032905424926976084751390510512010679353151157793364947312300739229630623162913175245537161907887234429037063089163383689261255154202075039975610595296964366623148589246889873772150183114125599648796511063925782139491594736252966355177687123858800711807754101598940162965150428824483272984304013087561304957608397723672968129115983736401394662232980745238973968773752011315719263531371176881021226140690579472252472989038767871524644614091338555691093171996199988942166988863943892603911282463422754119933583618059869988954327763730137892008234374981994110999615412517928888866120730835516335518769681627967447776647900331781964370151276149812997663215574769860441708646741576390772667672521444133922350909840860063722675906585693605069663685801435638871551437309112875426592517398764281725015240667853372543720559373906476933970436589167206523246428351326375030775500471441876914061906316458908316621196326273818715161442766489755261039066247653192015915875814183447831877426967786422856565222650193377234394546174106699603570733303551245550675069130840427615273033877168299194169886299808177236463450450516290315148058416609941416983994198465173226906351573611436392509504410611715359926123103414012979097575165478281679081002396205983253859838315214387138819393405176503903382778334488733009542621325617205975313932164290569121595867085142886453145994401579193147483796518543678314576909597289271703219598675577629818408697072541)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763488853013401896058120708609,3723874771756197669667310641666,314022468031063424305767595415415558895765323502954104435124143253123615150909154734121249635061699055604639526396421,571196159151632730378670890796986311576421320817158788518480984647137152330908302389231708429534456029702,8511596051213470858539216174947362878046064162226380952374630292728182845046396251406584235794952,1039013189845394374722643152573265024837765773624539922486118528108102908245519876311461503497,4991224191936219431106510251717946688648779876414983800825576010983877832977936999295689392404133976840708619,492563410275735563326268107805171291013927673181797560427901253092118101361681419276397600016120353944686302087717390,334955385490157646476284165997145450687781312492269955451806668242779563507372680997676949657174322246414735258001935,492563410275735563326268209659954168662430223184941668513305218548508398655429768271547501304853939377648972121350672,334955385490157646476284165997145450687781312492269955451806668242779563641329600683407870306781245672011922629829137,69726994851540752787486035848736582891919335822366252552021885144020133505506550537836151351850148370,3723869935315049426203943150099,492563410275735563326234810418086188428559765749434508348976618672725851964664338112739886869063019709014389137973780,1039013189845394374722643152573265025156542805787604397815260159284029120359276828159968911893,3723874771756071516092595741207,45191318283739038639238790670098968,334955385490157646476284165997145450687781312492269955451806668257746071961265335845942484629505077417573858649678361,334955385490157646476284165997145450687781312492269955451806668257746071961265335847321797426113879653990073087664666,200727545010089185018760643022959125021,1140866979412065987351930861707381013007304377023153317954807452980409227038895105628887425566,5376638963953664962981356231179811232034416026585874246695188209272361980198450543186173995850391356084458224082848162337,222053329880898093786921775699679663353216759067570848029279112360927979892307919382798221124091207864720069988918462976152936994,344805887039249535561760665428469538253864511725008666520334721349379489608379492513932426321449630834828853419024933,1921983935365441807634401953642822892626471,3495992240590191189818653909544,1140866979412065987351930861707381013007304377023153268938859601948090387849344686856484266539,68544546035089997627201163855540616956023998336088120761968949042312244975048099256408849788016423110708960535086,4679299414620748524453753164640300853487292072251137301034856367440745454438223084959310073295768585454592559,15992315341173478412426984622808586827794426894171758089191412138790262114728808944135742587035740504953784119431885617881206308665926195,2528945550636690743959642716626382103774956465105001542216760884498944081138106429985726148909082769916811298483350141095550038155890,571203542291081248577970007833281785953899791369108281571006579031028969609474847257396653249666002035325,29089035098831153174748398756677667689724639612030820981162967723271908102995320848774172573429936158477600902902697101992643,1307903929471516116502350267109281383035769975063319224754408774751150990603853854807766967005,42269215117471162128214846781694686,4679299414620748524453753164640300853487292072251137301019889858986918142444875150327055301131478674146697951,42270492671591704640658542677893856,666178499840068160417239992076971814087956451292832441152194441749402590102783649211518454617533868136727419474256610,1113222863223086855420263344923755493977332046041149018956104733171589835250600755889742159431272434344719,4679299414620748524453753164640300853487292072251137301034856367440745443139054855001752781171778131108930421,1340496505092867893882645398123831433612593469361974204764587021940821091400067242106701325253,233962301564951795799655928293380367302,571203541823821841363983540605505475279210458038468908817731490166109281555777263353715530226036329522122,8511596051213470717727892705880187083470977217532231045006282982505274980155589701619167258584024,17200721430230537551976871223206881,69726994908585222037794748332548873443656407569763217036737713428820239575951264399168455531024196579,4679299418448537588331831474722112807026321324587980416102506116846182728434929837946882524912958347845673963,1819043955020887311495921929384203359124525523518597224761583484342503380348747032556764469241889003493506431531200049886464254780415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 611641268805678363421885258427973972888944238917311843715502393223732792468189934062651258839563143036704519039610385141150121408038623299440179317673132810783500326893687173649190609909714710009074352389965326562619985904419295404249904270743321786702069738112893783438398692855563458775530879534395472546603043999250040091508763217231483845215992259599807817074268040300388075635729195224295603015897276418586444329337537477950970966314532639538126213102633512485514460894242665652894836050971914278652770394305223085770366474676826363203851569154985866809431424689796915154040680905148443935563391952427127828391996553781583674561431853576196625903815422889663345165376277273541404869788657287366354160394026378072531874302064637488511986658045749862110645518616481535913804119869263225618339731019622637988658345070395455710511372225775313878664486553269090277012653613955723644468562480527392430255758032411794952085524178613049732077341482803554525041208415449933452115455134676502776255554059417046840941116591370368867484860316009054569811919382872910809610101757955162555942063628487598874469732751103420703153777722071717609817000260115657001330368486730018611272248530518555180598485154049240843801288190766367799626060596748096467051376510708954866480958872374661777548987426398100312481781498557730302509410814180077823571529874105380517746658313151793055264565821449116836115023315677178811408174158053697124174887513968557052330254244846299932096973764370771009801576352877610498329771323236884782994932012267266255008646608620851384123540725816603919393147336990285133919780524377352091892670576730075503225610154246973511072301994039213756361520418454175682093316120125837960359808775014951108733525767078538572119827946581214971306630302201418685824049806539186667480996578243767568498559376935822968571988770216273474989480849217273296917095442917580646597776730608634170355740834953269232225409599295869799512855125537645588760407184410798037196567432816989182970219318689275926467160915536793245982934501275375822671252542267244929308435899283873344367720126477103666952741285583834365560750291210378282064121241186678519071355509734292020885575575742498243065459414585838800321693469255263871411687053732479720742532417394052535645950428882180417801071680934452942436079600576417944372762576546749708101435925391890218713522538277707207009206197228137297813429492175686880490788988988010110381702028791063728982304119837984053208694808722402695985694732790308900063597277387129741331876798393381811603693895574328144282863036254731002538346504690572627753402634177694537805191288072868605617468038216246495669204810409389746615902821549248481027868313693899197881930893052315221828340201730152545735027435267251283497028243673492222288853549821378083417059549386985185920961698706110397235942961173230133889726113889469852584054131630669898092462757239128359734010675633718357017660396095428509053578393896859623219136371179799107401724650171381756640961151634786915119533714655908561663137143945430434660663165616970203860600410)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38332820804573171912325145924733344591767896655881316770077543362075122018767607082626106352851296443412206691405,38332820804573171912325145924733344591767896655881316770077543362075122018767607082606299312222730359013820703822,4714346501600092891179363771471,38332820804573171912325145924733344591767896655881316770077543362075122018767607082626134158735695611614956987472,38332820804573171912325145924733344591767896655881316770077543362075121996987541514283645032937354685423219221585,79967857157698094491705489112647987408940726717302726095191941660204479109004283061374678540728534311837007717458,9706657346411806458978358012459037438926342244618204184566291872809259718325637952653572485425393287865410643,9780049302123488747349904281108704221031832324271589180525894715669641250360469466511813079124917309835158613,9486481479276759593863719206510037092609872005658049196687483344228115122221143411078850704326821221956166742,9559873434988441882235265475159703874715362085311434192647086187088496654255974924937091298026345243925914711,9780049302123488747349904281108704221031832324271589180525894715669641268969985995387399735533294400953230424,38332820804573171912325145924733344591767896655881316770077543362075122013323089211871283896808736640105529320537,8511596051213470717727892705880187083470977217532231045006282982261777099591354053605821985694810,79967857157698094491705489112647987408940726717302726095314541303473661009246307898392956167917785824444939347035,571203541823821841363983540605505475279215394953924450299234414960476678615562188982036706827124344988764,1414231470010660730432434551113142092123982822505457944177930353277151746599058833358699201858231405973516367681943461314228507485278,12721091906643131245343599072591192493280847794850571512870256415793608810633764626815906309153722445997798812430414729346999414381716575,8511596051213470717727892705880187083470977217532231045006282982261777099591353963529431391773792,44375954377103547676219227899841399132740138431273622438569306207996686533424968484053907920155911900576662215353767810933857,189559041062640119274610267171132452685845610422649555100057302301134032789219828909258193343993502033500181788642385335393821794,9780049302123488747349904281108704221031832324271589180525894715669641250360469466511814112286709423081104483,656327998529500117551435086813941800785451175120345977379783716952192624089868873496641057058011977462838310947890277,38332820804573171912325145924733344591767896655881316770003983576113559353566406425075298666411044964217777136742,4679299414620748524453753164640300853487292072251137472698306571885168807748425562789467621842075944596120681,38332820804573172412983780084513775488464906926965080322063919747453946310614430003779730844676385504593761641578,4679299414620748524453753164640300853487292072251137301034856367440745443139135984640167387853473919577203819,4679299414620748524453753164640300853487292072251137301034856367440745443139054855001752781297900910907860076,68544546035087536803249569093855248945150451526340750813994964284060179407329839882050326488266698110435250513208,5215248346573233176127861282929622989888809414534047777143272602163966740806593105580575903478266755664177315313875002683,1039013189845394374722643152573265024837765773624539922486118528108127087352460200624271762912,38332820804573172780106553376118450430932300979477078547585539046579217966286633719271830058908434603452208883169,38332820804573171912325145924733344603528693313658774246174306690928449646390800655686490652539299558397340394978,38332820804573171912325145924733344603528693313658774246174321657436903539045648921221462983294470717520732071395,571203541823821841363983540605505475454459984804075572582696477933654609394056935329020836500482897847780,38332820804573172780208408158996098933482304123585163951550995436876511714635628869173118792493867566122242516453,38332820804573171912325145924733344603528693313658774246174306690928583603310486386607140259462725155584712222182,38332820804573171912325145924733344600814816222159175915934361729787505364489868182252472611224483338117376484839,38332820804573172746809166291015865063024868616424999622951119654329820949205470061558683001574198931539259139560,308697191981900039787279319313597463433772400396729403522165878925663945068516811084490192190929725284814357012446526984205477353,646477496980401497748365326788905897334181240302729615712796766206768447400296306730887480111452815647578461856441836,70273941129705471541362226730884474907384156428032423868578826427163842106535930162454517381196785135,4679299418448537588343768446719647990286818612104509843258478153712587372293983585939706506268571927983531505,571203541823821853300287679000075993318331753567730582327682200630752407068760299524979514352061347112436,38483200975584932143329593866728966251533104918423190379417377841347775627407980498967439322524023269980524094975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 118093923313809495498530339044997614584883176937436116196171882446359184061954872553534431631437230419387959507423851986764323245287969871054281448893202457780130761576837409127983022556314099044159345715684088249311485625624078920573818194590398697766028685727495561857410260671056840447139589368972823550728711733350079290842097217849635282917935248430307728324971435875180786554498400922237105064909862511578613361235481451598124912301252427451865748409198858566156153188824679027769940979561614628028993195808425032383075992225885369440744761805843519602696053517992473323123227001736350015985591009456053598826127774416244959089017010345220372089883569606545255644558450969653060992653085576924031170880914659570983032227893719793733169015914187231297393574383170106791150009281817579870906765536481667131926712687910580288920636211197745067275211353867051017298252504034280385114227590394056434637161095455610755500667337261740458659715710313075640620700180281111863630027679209751193033253488624485539432872653993942621590157296802307183620990087580645999081037978078909184375205511523309320077213746463535443380840130163687084900337215560312820655090017042907676293441164938850760854714356580243992090658577690368864703993406614545684830896542583194778511168255784528220749322428701995055171316035913513432736721448579372927045053974261958605388823756906141749282030991829788022879545993478630722917697987613156456672000470397487091520727502138485175844733643099365759450575054489301139639399703143874265130551525055652563074242835728276640913432876949509051575714141108438169891761048688789807256657029776789336703137298842882091533526941519861632019114067847672751835793072454968224266625582575946560639284172650889791150864474845349041345800607238806921119103195698465992291220379083266818178862448688595404408487768340032911580218287269108036765456772293029519139355045945070484472236664212408079295818629287539385663360893798013487116260799684782246841472286257059021370205336922104476121334500517660342869686245429139796936532772715009754082903526454471987771228382587013430871027028387209847028787481089397112957261013731491501302124232152166527123673455892549283948642465311049913392033227147996850912640092957412720453271154022825958389494439237203303990185585970392728787224158143818508869960013070983500639202375332665913433295627424376380208662176239440666787921187750313898036328352757070709938042573444077561984069307536628713241829636066862026891617569488729055748460063446172710364984979411292810720813619565871366635280369952491494159803355366784416087944801292990304062629453044408357138422609623709229933269244817328222176965777549547837031125479806027602151762737683949017728441821127853983683492217772957222336719213271601784358665668078780741102401126854668416682329665203088749224702595048588413977509543981725844377316358490531961497207262611331806063238796070073332913245318884804565150969709954614159329382287769190915982228955871336397937975259076974549736260720009106876624872085422975821151650543170418921595317)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4679299418448537588331831656936255205808241763131539132735676273682054601980120355185407281276315399243277831,8511596051213470895592684730888545413588460587974348400945696244102007255978628899156569331181066,2024940591501794813698150990278240423338726556452220130997968276224460672026132147435380778507,363527818257232262563587914955500741695407214028993515016759756455908856081817341821369613681917230289524017901339853622024971788,1438274231956900955947123932215150224520818762498380010547683958586148896804342264731931878927,249905249039367586058801637076544169510,612000741558587685685632500738064542489943299419529182816521275558589281416262288486026720508584898420501407980431138,135891462873195829272359428752388107509649121945024127847417480644842473149380945029577616451113691093,38332820804573172746731755442530993983723444705635498610823400476300890269045837167041386584237287718465466116054,74707121772286348599572147642225581777345619026910510074716278335381354566275757358448570341427221200579934136288,336450965775583679950517463938478439904035758396916588118690439723132513874935893009520455472538172762686644927455857770326239216,112330628083154398121092908957131188171475836782394789328704748543634030780449777822439445485751921258094385468558934566979482586207716248728888542341119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11976580909376375808335502965738669070272905458762918436998586939814628395540853346431271986883877827647139270391191709515941776381353392211261450441410909030772068930834197237023261329177864209729941734242325657596916533979014271474930423823214118690273809845561505738641789189808430687209583733829717675705441813488276291567518606225199176884282351330506082498590410499222254984156530947863470977000444872113496003715162999344813951694990790918539535756250198525128986460859452958546920126927916293802284497863268953015833152499692315140608673081774548315996254640352879876091242247040618497469684238332327624704215741219184138241317888619037524574514386599362402411844237092387220008230741320107108507614569358737024775845116159926104294065264175519581483637245688242366972308181070936948115143004964249333298398368515087253794457020546076469760578836483213975700075576311133508887925123302387334758561260786011958430085950462553403953911509853164914615922533259874836797685096029282869824808321854514993668151988355303510271462723886146482831956904763345671806024902127140348318965365384523959907187383234267914803827951182335575589604288765388281904702186841920967902936989141285776719590489978473649077556462496623917229429425166096692846717453937344309306251455913106242164515875566072084192439220919574049728528190843010232251510283212336614597479730814603199587762281652883017819325397927816611276068389738592316869209386630647292300716694044761741126364595248082937000130801421941119396244946370693292185943073791355061793327401334635290685210669271744476411997090695389277930207641008859336124568370102698005821729410554424539670284914323200816196504221756312774233222919192542866428634224156685255805546377140487429696422771739982604405838767684433931658698739537417321154776486027236071902746352032303826346642103726270545333356309964708541112279936657634682130186577824943768804076546565313036106405240920772247953549477015401059620375407705545495175811528406124423523755904078548834296119180468554843392681000742718173641291767322661794808308253267700797353928127410771714438356611919821651980680307823701986086820925675967976326977538226832692486337304882716914483896648863254000325615236288757736578859299062126248137618128958926458101999467615450347022722059102745012903407060136561123265402980853419159626977204084397932303551913169624101713582491193892322647796099960110691546252868239366316975457359853500539151307302639706427664557968501907644609519210555513109461546821721474427652275331095828872214841832003377101077602199659818420718464032950619956196506787396849094978751866612318321730495965353361666425678806502505773114081117502135763664641612860767959943449109957039929665800431657585543238516093726524524859362288415488095664105295173053392237747188073367379847006245688911926114411770787760084924)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69726994851540752119626897046570492587794245366024036720780684074476128443255982063667267588482771188,8511596051213470717727892705880187086082398665012055226902611224854766586624783453913186046159099,571203541823821841363983540605505475279210458038468908816635363938108445667565724690996790946650170435888,31072455182968309738073379944902212581588127110794733674575398892043523743562613573162449844632732854612470410492698180037007,1039013190695334285147806480047919032611266086949060313075774873189273708353697770331428727185,571203541823821841363983540605505475279210458038468908817731490166106621476915595226308108034426104031634,69726994851540753758820481961601064426819035190093771796239123866325696824931137389300658930758822297,290160055173617902876404122,1039013189845394383769894137482084266854108645042722529835911863243169193372401624254976731555,571203541823821841363983540605505475467949832370247398757432995413847185698800813850459699340577911974325,38332820804573171912333300036881792121925482443313124763614592899999612128610434465040021371690427511499038763491,21073691116048499825276332236793336723879796727593783722597937216512880397042036478916727287310173740194873219769328851855848,4015982558646724742429733731961747603239732476511773779286554569624983573886232308695637243699967002273497661580995301217889334145264489868295685617230911760557278199130623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 89729585956504625857237233371560836684975587896151617588530327256818217079635236249443600164588790270863202380263120539972112394594437733783984380129330512146175828449554143139232524143651857566163769265360120138428862349084314310236424496343108907169485125541691410476573140730557036514956158242458166022138080713443385536851924118832861752458020355695741429003836236663177832452423313682765453985721110812648844675879135229243623188178632710148416730309712165504335138292489318228140134063624217074376955553341062259565843842602191879859032317630842555498158416252632941224173924769975419523730031747745675516148503767064105024602996973167712435265759334986419389006487796272158154201176359763206401247590955219357452091948082800760667714590023341737408871841471134003340347211080484391096427032094113118993364860596119769375757912036059658971785238633821976057359329034832829010334883934227351795600278966033583219249005776699153265438503710737800660258576783061562304761879530084336775916333745343372637892882626018166687251353893919685868024357301297520049714813002341667147784768355642578804716628617782487309490038225191106365269995347010616210284857436005394792513707910015563162416322110461021919985258542817898620920158398815450704846370830829297559059064164497623905497581415696711480209453715521596438945671078802916193564366018298261042291823510719177010722252148450551677097405489115783575735775676440337182020019691327153560941795310112998779838591221444860049450213725454491901941059974497332679534972085742471591007922526915080051766397144109014491168470908420057398401180986418677880133859130411496683197204132992358992163370832569943249153786321570655370008082843183307739862601126899393672435657691012091724893003343665065481190919428713148918562769038737327252636144084470401864324804975551970255936443598175541108235353797665516419336613714787616302145969942498117702495002890996149586939535757695840805815736287988345150971496019693560401852100607637525351181428148360255282184366407877363119662000574739044999168005523327431125915416102957436307718077227379572320459144736917704354851758771386222490645141889007035418228237445086238158789365074670878567943234739976850655516024472442214801517801353258372929866119826953701116396318479927998995334974063835656117263407534053346465755965370076041756305032041792043727048260544604422582443092545765273641266523571021733081613158367599107491141970986772248000160696633376173490029346322107903190352575445991409154839981809136858450167417006268945376236314030466399651034738703254697506507153083627570479088778105917467131436686310841752412636806328893927936209798732170668718442028845339650128084895082321695250773427119906451414124252014949985083686755345821033150555055853480277862738027225918160912415426553529097503853707328729746255425309837745626560003484805027709437450017749963883153952803003977262213199939298261206223033367276424502555603732338838933)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126832664776049118008135150460603640727266329788151846006606265638196155791689438025853519]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 80 s13 10752 (Replay.Compact.unpack 80 10752 10295214212121502692818288710284018780687049900452541560315239041559472108275339414881261951231915937584829316522809697069596018204087513554551007420574994311127118404474907619337728012488897169146732038350016998258550554929723410195406439087708753369218382624851804634435583838941554035134629113162171178305756256484672418286470384147287398281708330706894341479987734671196134617372492169015138374863757541043942150326692468149177585996)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823133985895627847594793806825455682667581806101961654927368 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10831
  rw [show get s14 10831 = 61514547649963748823133985895627847594793806825455682667581806101961654927368 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823133985895627847594793806825455682667581806101961654927368)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823133985895627847594793806825455682667581806101961654927368 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823133985895627847594793806825455682667581806101961654927368 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b125 b127
