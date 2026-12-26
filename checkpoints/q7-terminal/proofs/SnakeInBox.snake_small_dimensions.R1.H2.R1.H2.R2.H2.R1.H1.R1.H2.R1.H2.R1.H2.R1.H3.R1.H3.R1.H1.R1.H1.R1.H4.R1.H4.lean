import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37935634227203) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40134926082057) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309261) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4210959))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4374799) (.fork (leaf 79715733987341) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4276501) (leaf 4325653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))) (.fork (leaf 31339772583959) (.fork (leaf 4210967) (leaf 18143619768341))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48929945346057) (leaf 31338296188937)) (.fork (leaf 48932092846089) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (leaf 35737953378329) (.fork (leaf 53332286906393) (leaf 4227353))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 85214231748619) (leaf 85216110796811))) (.fork (leaf 85218258280459) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358437) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284660587363893002246))) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4309293) (leaf 4358445))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049777679)) (.fork (leaf 96214716899367) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98410250543155) (.fork (leaf 98414008655923) (leaf 31339772813363))) (.fork (leaf 99509359386645) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 34638441930775))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 31339772715033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)))) (.fork (.fork (leaf 4325689) (leaf 4374841)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 35738222026797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638576148527) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 55530236715013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4391243) (.fork (leaf 61029271330887) (leaf 52232104501263))) (.fork (leaf 61029271330831) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4342099)) (.fork (leaf 51132995510293) (.fork (leaf 117104230178885) (leaf 65427317907527)))) (.fork (.fork (leaf 52232641372183) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073))) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 67626341195803))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 53332689936415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482776643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751212099) (leaf 124801751212067)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 61029942616163))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 67627415068771) (.fork (leaf 61030076801067) (leaf 62129722712109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4211055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358511) (leaf 4391279)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 67627952005219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 69826975031351))) (.fork (leaf 926053502972490749277473914966) (.fork (leaf 4211063) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023743073))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4505991) (leaf 92918464454791))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 88520417992841) (leaf 114908697059465)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114909770817679) (leaf 88520417992721))) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114909770817553))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 134704470073493) (leaf 1005271996146377638875499642902))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 86322065858587)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 92919941079177) (leaf 128104447402121))) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555181) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 134702322573365)))) (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 135802505322663)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4522423))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 141303955857593))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 106115691405487) (leaf 140200686117051))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 141300197744829)))) (.fork (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 4407751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 114912455614601)) (.fork (leaf 114912455598217) (.fork (leaf 119311039013001) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (.fork (leaf 129207314800843) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [103, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 113813078204559))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858316945) (leaf 1148880900271092483463989821520)) (.fork (leaf 4538833) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 119311307415701))) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399))) (.fork (leaf 4407767) (.fork (leaf 136903762043093) (leaf 1168683104938148213610415063128))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4538841) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 122610245099727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))) (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4555237))) (.fork (leaf 4588005) (.fork (leaf 128108608643239) (leaf 135805190037671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4555239) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 138004481728715) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773485231))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 4530727)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 134706483601589) (.fork (leaf 136905641205973) (leaf 136905641205941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4522485) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775325369) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (leaf 4432411) (.fork (leaf 4489727) (leaf 4522495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358969537) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1138699)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 4 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 16 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 137998441078801)))) (.fork (.fork (leaf 138000454344751) (leaf 118209513185331)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) :=
  ⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 16 1 (by decide)),(jointC h 4 1 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) :=
  ⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))))) :=
  ⟨⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 10201751576)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204291) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) :=
  ⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 32 1 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩,⟨(jointC h 16 0 37 0 (by decide)),⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))))) :=
  ⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 0 42 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) :=
  ⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446))))) :=
  ⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643))))) :=
  ⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2744331) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3121163))) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3579915) (.fork (leaf 3580043) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651))) (.fork (leaf 3792907) (.fork (leaf 3793035) (leaf 4136971))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 0 25 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨(endpointC h 4 0 38 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137099) (leaf 4186123)) (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 23690608656) (leaf 24764350480))))) :=
  ⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 62 1 (by decide))⟩,⟨(endpointC h 4 1 62 1 (by decide)),⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563))) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2482323))))) :=
  ⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3793043) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4137107) (.fork (leaf 18321965080) (leaf 20335231000))) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 38 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482714648) (leaf 23019585560)) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) :=
  ⟨⟨⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 42 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 32683261976) (.fork (leaf 33891221528) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187))))) :=
  ⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 50 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨(endpointC h 16 1 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811))) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3121187))))) :=
  ⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793059) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 23690805288) (leaf 24764547112))))) :=
  ⟨⟨⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569853480) (leaf 26106724392)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31072780328))) (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 18322145326))))) :=
  ⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 1 1 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 31609700398) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604))))) :=
  ⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 62 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32683491380) (leaf 33891450932))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 50 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 27717451830) (leaf 28522758198))))) :=
  ⟨⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 13 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 33891467318)))) (.fork (.fork (leaf 34294120502) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (leaf 19932905536) (.fork (leaf 20872429632) (leaf 21543518272))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 62 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (.fork (leaf 27851751488) (leaf 28522840128))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 14 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 32683589696) (leaf 33891549248)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))))) :=
  ⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 50 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059))))) :=
  ⟨⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793091) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 18322391116)))) (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588))))) :=
  ⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 62 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25570148428) (.fork (leaf 28522938444) (leaf 28925591628)))) (.fork (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 33891647564))) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 18859278414))))) :=
  ⟨⟨⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨(endpointC h 37 0 62 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933020238) (leaf 20872544334)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30133567566))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 18859327572) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780))) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988))))) :=
  ⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791439444) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 34294366292) (leaf 18322473046)))) (.fork (.fork (leaf 18859343958) (.fork (leaf 19933085782) (leaf 22080569430))) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 21 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 11 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108))))) (.fork (.fork (.fork (leaf 4309261) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4309263)) (.fork (leaf 4374799) (.fork (leaf 79715733987341) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4374801) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 683387635040034771392100712452) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4276501) (leaf 4325653))))) (.fork (.fork (.fork (leaf 4342037) (leaf 4374805)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 688339999733990172990103502854))) (.fork (leaf 31339772583959) (.fork (leaf 4210967) (leaf 18143619768341)))))) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 31338296188937)) (.fork (leaf 48932092846089) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (leaf 35737953378329) (.fork (leaf 53332286906393) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214097530891) (.fork (leaf 85214231748619) (leaf 85216110796811))) (.fork (leaf 85218258280459) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 723006552590849304252500951044))))) (.fork (.fork (.fork (leaf 4358437) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 727958917284660587363893002246))) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049777679)) (.fork (leaf 96214716899367) (.fork (leaf 61027123585039) (leaf 96214717030447)))) (.fork (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 98410250543155) (.fork (leaf 98414008655923) (leaf 31339772813363))) (.fork (leaf 99509359386645) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))))) (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 34638441930775))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (leaf 31339772813337) (.fork (leaf 35737953558553) (leaf 31339772715033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)))) (.fork (.fork (leaf 4325689) (leaf 4374841)) (.fork (leaf 34638576115739) (.fork (leaf 67624193450011) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 55530236715013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745161) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4391243) (.fork (leaf 61029271330887) (leaf 52232104501263))) (.fork (leaf 61029271330831) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4342099)) (.fork (leaf 51132995510293) (.fork (leaf 117104230178885) (leaf 65427317907527)))) (.fork (.fork (leaf 52232641372183) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 53332287348761) (.fork (leaf 48934106505241) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073))) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 68725987057693) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801482776643))))) (.fork (.fork (.fork (leaf 124801751212099) (leaf 124801751212067)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 67627415068771) (.fork (leaf 61030076801067) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4211055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358511) (leaf 4391279)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 65428660183091) (leaf 67627683438675)) (.fork (leaf 68727329415221) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 65428660084791) (leaf 69826975031351))) (.fork (leaf 926053502972490749277473914966) (.fork (leaf 4211063) (leaf 4301323))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119323) (leaf 137997233119291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109412615250051))) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4505991) (leaf 92918464454791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406)))))) (.fork (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 88520417992841) (leaf 114908697059465)))) (.fork (.fork (leaf 79724190703633) (.fork (leaf 114909770817679) (leaf 88520417992721))) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 114909770817553))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 134704470073493) (leaf 1005271996146377638875499642902))))) (.fork (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926)) (.fork (leaf 4407703) (.fork (leaf 4522391) (leaf 86322065858587)))) (.fork (.fork (leaf 120407060602907) (.fork (leaf 87421577486363) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 105014032031887) (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 92919941079177) (leaf 128104447402121))) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4555181) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 106114751766673))) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 134702322573365)))) (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 135802505322663)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4522423))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 141303955857593)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 106115691405487) (leaf 140200686117051))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 141300197744829)))) (.fork (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (leaf 127008023109831) (.fork (leaf 1124119076801860423673539772486) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 114912455614601)) (.fork (leaf 114912455598217) (.fork (leaf 119311039013001) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (.fork (leaf 129207314800843) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 113813078204559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 140203773386959)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 1148880900271092483463989821520)) (.fork (leaf 4538833) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 119311307415701))) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399))) (.fork (leaf 4407767) (.fork (leaf 136903762043093) (leaf 1168683104938148213610415063128))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4538841) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 4424157) (leaf 122610245099727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612367)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 4563499)))) (.fork (.fork (leaf 127008962797667) (leaf 133606166782051)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4555237))) (.fork (leaf 4588005) (.fork (leaf 128108608643239) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)) (.fork (leaf 4555239) (.fork (leaf 136904835915945) (leaf 136904835899561)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 138004481728715) (leaf 130307900154029))) (.fork (leaf 130307497500845) (.fork (leaf 140203773485263) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 4530727)))) (.fork (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 134706483601589) (.fork (leaf 136905641205973) (leaf 136905641205941))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4522485) (leaf 4588021)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775325369) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643))))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807))) (.fork (leaf 4432411) (.fork (leaf 4489727) (leaf 4522495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1138699)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1335331) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823))) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1990771))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 98416021889041) (leaf 137998441078801)))) (.fork (.fork (leaf 138000454344751) (leaf 118209513185331)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 10201751576)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2629643)))))) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 2744331) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3121163))) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481611))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3530891)) (.fork (leaf 3579915) (.fork (leaf 3580043) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651))) (.fork (leaf 3792907) (.fork (leaf 3793035) (leaf 4136971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 4186123)) (.fork (leaf 4186251) (.fork (leaf 18858770448) (leaf 19932512272)))) (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22079995920) (.fork (leaf 23690608656) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25569656848) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 33891155984) (.fork (leaf 34293809168) (leaf 2236563))) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2482323)))))) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3121299) (leaf 3285139))) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3793043) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 4137107) (.fork (leaf 18321965080) (leaf 20335231000))) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22482714648) (leaf 23019585560)) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 32683261976) (.fork (leaf 33891221528) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187)))))) (.fork (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811))) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3121187))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3579939) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3793059) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 18858967080)))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 23690805288) (leaf 24764547112))))) (.fork (.fork (.fork (leaf 25569853480) (leaf 26106724392)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864)))) (.fork (.fork (leaf 30133256232) (.fork (leaf 30938562600) (leaf 31072780328))) (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 24764596270))) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))))) (.fork (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 31609700398) (leaf 33891401774)))) (.fork (.fork (leaf 34294054958) (.fork (leaf 18322194484) (leaf 19932807220))) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32683491380) (leaf 33891450932))))) (.fork (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 27717451830) (leaf 28522758198)))))) (.fork (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 33891467318)))) (.fork (.fork (leaf 34294120502) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (leaf 19932905536) (.fork (leaf 20872429632) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))) (.fork (.fork (leaf 26912227392) (.fork (leaf 27851751488) (leaf 28522840128))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 32683589696) (leaf 33891549248)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2891843))) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947)))) (.fork (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963))))) (.fork (.fork (.fork (leaf 3793091) (leaf 4137155)) (.fork (leaf 4186179) (.fork (leaf 4186307) (leaf 18322391116)))) (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691100236) (leaf 24764842060)) (.fork (leaf 25570148428) (.fork (leaf 28522938444) (leaf 28925591628)))) (.fork (.fork (leaf 29462462540) (.fork (leaf 30133551180) (leaf 33891647564))) (.fork (leaf 34294300748) (.fork (leaf 18322407502) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20872544334)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 23691116622)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30133567566)))))) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 18859327572) (leaf 19933069396)))) (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 23691165780))) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 28791439444) (leaf 30133616724)) (.fork (leaf 30938923092) (.fork (leaf 34294366292) (leaf 18322473046)))) (.fork (.fork (leaf 18859343958) (.fork (leaf 19933085782) (leaf 22080569430))) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975040,249068825962782262550728705,43893531317140859200334999466348547,244597423605445758851319034609527066628,244597423575720689470342858365197520913,31583474091724636917807,29858083935002714665165517558812752,15659842670925289361162544214577234,291121621571191648023484479724003725395,1911588589766211018007340781659,186104251986542214890497141950568992860,186104251986539797038821883895200616541,43974660955555465882030788471492705,204715715923834479875035254791665913956,252573765106094788093570493781053444198,22717804197570936019325552790081640,2795589178279578608743152335584827031729545696354209435756,43567507215594198805125342282715246,42512821916204311943080085215842420,2466242550864079988654623821955,206045106109574001498458168018311352502,3763488851832612090560235606266,19180040270022906191279623248289334568771031294,1889952174657320603980293751762188506274582662225660005479486096941136982381596927,1889952174657320592461761850513746211189798384324206470600335037506077938941333791,4536095224758256227553485590816,32886730854116157514563312765433374896712696566052,829396572016950001350871239687040402825289165572273218391282749784,9991871886112565771135589411259701712436433266,244597423605445758850886686846007808373,25151990491887668129870123727786364,70000534780965916347454714149118311683193241492572342002394495031716731971936302740447196802038469119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15684740440196647675523182534651824731051657066848051416996550251256823774885898844964865502643158283196320833348598369436783708516528344656773941520679951747392159926572864203093487762032328721987478699482853881630899550302692564339159597220156611080756875774614813369913781476529605791926823621530740460197266757660881849582304480954295737180760168827963417355796018382111898858955769270926076530315062000725086411137794994358971768222889599817238891554279026003117105362870470418774134540958289007597435596670790418389177892306368871480843499717299156370538032228069118526888810666042568490535854455569382742464411720493674521200534824713376296900038028252999900095724831092128280832056006990752352471478212069692259864509193060389382372820138294043687539889071753122805412932588489889957197017404769075333943917075310990162828515030195863274079722134675722291520246360011988736058236011324992951945203357171115033071854120297827459732859529231852421785383180118325150941029206293275057792181351010774414901467025373446540146666044289394088500293330625613986475841041590724690036784782874925388114500676265447865625416310617194318250435845996200437040093478920345722803868535570946452615448665349088190744864211356220002649160416660836778478526675991678124888492525442278829672062223332027162121435310678544492565347887954873429721847488627093343992187409226384666261455876929297127931211262907579685718488043751318856904978463309744384071649875637118606286538764557287048006608237449957807099970537072881593031313773964698281764742743513079899464988976798863985906402522392536354689875113806804888070327546570239002042871796420422232466620977945893895359471311087790218278909525342803819546538988075838077452932154373462972577973272044676526267231334023840621817832351798340176464476591485326106757202709205822705240259566880168342185613343102696206001387202448005768254091537355150197246628442447708841802432078743761746707649319723117010530491137185598730687323872790980012074601443077991684697622715266886084976612724659864881780815780884144244016894596072770601157311315306049922185560864389863986349177090815068848241734088348666446468962137720515434146704728700040042993355492527868043925702570028528661081404628668355615786379808526583593449698354816977105812071189588757120905475792231466546952456732313527961567461617163244262245485371498826316152086567381463772253885743802172954323166482322855780464907053043663437730099224374857590083457202271876494820267394066576205377460064751238089693162384859471334317411851278093825460167237853811110185328287786543988954597218222931249618233357264277913913948839307762735913162036785987455354053040571451549738971159453184358113374928472955140774545795905883385014382395256360711776489055534280262516777592635223054136168902561434334510829761229046954911657241974825338536977816505195031600830356649390676484508304832163219022)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [281815159094122286975633414628268479001,334986226591506927531424742891830645274,233962301564917945434038904101108486684,36348613619248819020206102291976824,204715716399240931661029344854877540986,43567269502090665129625028923593340,180786691055417244786286724495748371072,233962301555033768375663631139632321154,3169205089899514502266808701571,281811994949073091083036218040371122820,34400878286054996355003299541553799,145237709448,281815159004971260743622292214492959372,24989711405599679413259709092336270,147387617935,244597423605445758851427121000583959186,139865002646,146311647895,281811264772426257750606996552715342489,301049833310039371456189084,285804709508823820836869160389517447837,307072357253233727294579514814862135967,142011241120,2341300877964058310528334680027441021751969,285803329829589708031888176537700602531,15578396065443909484708332898620069,42918648374063510722972253082227367,1677031148742581720629928332301936687190697,232140323415797669238149803,28337441763843861025453,212692057929625910616795628322530792114,2206991148294064896001969964121238533673771585601999573683,3169281252668872079474821173940,22068687928586473165191941049291445,196739374274607258476056057037340283579,25962752021863400093065534578922174,25962752094399687139706233443357375,212692057335377215059369014069516309185,24015492156778941549673108508283587,3624840776063483376198047175370,24015492156778941693797094019338955,24016036828635119678110564402598605,34401264525765547754731697400451816,186104252075671479867369263687937561322,43162096766047774152942870219264747,24989711368122979023220606944547565,2308641084901010426155525582032168899842798,34235115429415524529280858341656571734704153510188121506719985126804132597,43242750948432238402841872903017214,66265298808847388578582,285803329997958015855437189731939980056,4199373111202938668743448072985,13551206771319261466014984026112528693842222354967968406276867349140070172516494102690274786513690,13551206771319261466014983032058855155997407165903121625232554966128099596811775865678509482545947,118666863407388927282779883179583202121976670762068020758803166256981347307777642789088982339120370461,118666863407388927282779883179362346238879372720870108571210301442502911820668190419323781563958792990,127415866306520974980269921039389266552602154650148703159500799562965965978309375806796381426391552801,244597423575720690355786573903255999267,285803329829594543882776625237187826468,297767842154862020708585894520412967718,244597423575720689470342787995647120167,25962722349988821341376621411570474,265862395022569459364472591800288678700,2911758290802637286683556647725,2003742094175831478059071972453712238383921,22717804197572706780649241734026034,38332784142195863441019311445879350421304322758305383330404503845387292991280990736396296868340011881747594711860,285803329829589708179498160130666992437,2341300878207387803441047987334787848639288,2911758289621937579575088452409,37321971159045143031472553543996219,244597423575720689470342842972034732860,297767761025218770251015761027040023359,4679294938685546743294762028752133153869392072279927685269129314965550141785849939286911623448544052481463105,40891863459700451058728490971697987,25962603507745050016945417319125829,140939268934,36348603640774365979220955191317320,34887794776707811614253449079100234,244597423605431251003163465779297948492,41657524977320113908159717963498964063937754141521,3961659608259324773984574608212,285803329997958016003047179914728379221,42594189297145527381072347183256407,34401314102605517420796239815283546,35374632025900666463176820036080476,4575714140242945341170752361309,334986145461851585601670849906387719006,212692057454238801643915383324452229984,18590801184195158691647644856163231414187212702447941337061285900692241084839838042372370639983457,44542568424457712653901311507501923,196739374274643526250824648695112405862,41945152189828673927506035142103913,1654200045327058284422123414276065198625673146930047564485990902094932794897694271199674209130,2733473160643470340087429075819,204715715923870748239973569215937516397,19148654842297997078152682354250608,30830530399281991810323858977592179,30830976061325863755319075577107318,3268289863133308068728265839479,4199313873395037688543783949178,18323802804705044931348267142892037399861874637153359740817905699714463619117257973619500379116413,1383005856507937219655295756560047774142849795557299075,2674044785497858175912212894596,24502874146735860711267074377716613,38332784137713639559363060426833918687210285350223598894923175528742551113774836213125354702607291513146712363913,22392612138036380899976930207601546,297767842768886324675532517439380132748,256314707251108159758799757,571202995445013021235530528742301320667046514505080483692051088939002168290099180231426535272296269058959,1229689590383769420411740196334343457466463693064360301891058961823432692100376291409061767324382200435600,4679294938685680266937891469997017985009968346220052983954049402953584365167870500784131750748417009802908564,13918329543118167886430247326360857726559870303195506057594926303893037880285236114447734759592853,35038538815480614963055625137965399374784324196594568240073165302056998939435109385279016731730369291322365594964470098138008,265862475865002157194043504385235358618,2384862337841872064374718752991332957623195,18190303614959988051220290738699961955765279347908811597489009519537477331846517214493658933466013,281815158995077412869076046160164295582,32453915510862602248077773164024736,4199373112531194322840518398883,42837340469862738669863241236419499,43162591934802553608735312398390189,43486615319706200879726026239841198,18624175981631422911685067070322130665977879960609764036591708425814463268055160550966479422591921,18290428007268780711332557381176659711137281122394279696080277094904143881492484740275985281291187,18423927197013837591482246237812256718299950155041570494201967195393032614353774774652420411724724,18624175981631422911706779522765652229043953704012506691384502346126365713645709826217073107375029,44461359499843887198057040104985526,45110475893359959425771834543510456,45434994447018386152554990564086713,138791064506,138791326651,138790015932,138790278077,138791588798,138791850943,138792637376,138793161665,138793423810,41944676733798531495709248820712387,41944914447302065171209562179834820,139867362245,139865527238,42269195287456958222492404841288647,42269433000960491897992718200411080,145238496201,145237447626,145239020491,145240331212,145236923341,145237840846,145237971919,145238627280,145238758353,145238889426,18056804425214931171048889429620843385536536571858778144574525498736686153394677904866630118249427,18056804425214931171070601882064364948602610315261520799367319419048588598985227180117223803032532,146310075349,146311386070,18190303614959988051198578286256440392699205604506068942696215599225574886255967939243065248682967,44218049870799285927118155486925784,140937696217,140937827290,140938351579,140939400156,42593713841115384949275560861864925,142011306974,142012093407,142014452704,42918232394773811676058716882441185,42918965306053428892623565096096738,143087670243,143085310948,143086883813,143085048806,143085179879,143086752744,143087211497,43242988661935772078342186262139882,144159052779,144159970284,144158790637,144158725102,144158921711,144159577072,144160101361,144160363506,147385390067,147386438644,147384996853,147386569718,147383817207,148457952248,148458738681,148458935290,148457624571,18457301994450101811497955999527634407024543669800650538939595800203352351978548007995935509550076,44867086978116139380684467528078333,149531694078,149534053375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5908450868593502186341937398589684097619046212584979758762599322884162034437256231692999729736071460857299038049509556556470312266632949440759816449525033730858618154063553465448325946541202649175142776223183389574041258441941962594667958442598345061430868052756770707035158158143123110517253366968490641407325728050252119542483045247242507554000426535545260136801871028576633533785738478509115436744873543313145456239033058857490236530265230781692737617482571011062082180876972035666087943395949225685342684506883480591496805078246300502059496295812193360861556114450246748471683625910775432744992968844964599749638573383734599556705491742344099604376329439156576843104268506757246203978387485622899826268667356108252106223646797104446546860113409036263106169804548570564245920924717966143505948326832522745631614498894501703896592250997317088417454677140434502064625213424172137240945246787651430306231510146362603637788270610752281065249945122661871022292414785345925994573952468735853962090210352319150804539280488510984225837397125987628664918403387627008673238015064820852327305562155653214622271160498232048501045292667830733374728208244596153201126415693879095519165269192303132660629357004069354173130849722487097890137708291610188011451185194555806855081828665648366170726920366743864302458079485001759020613753837878023509315504833967447717244823608147005570082814253786017519548199124646035478646463901473479662541564675622320363519502334535023678053760611453538929671414549339068644021244702579230841479863846062925322178619716597133970946411209868323343042054833891124948764470143392748699353461879265326864955864167661311863790869723140958156798594959994178813665197176477102646963764469937902574909685293498605393356657584257775319427513598585514100013024469826310395185782498319010786195665337807979205215581785758274486198021306161174788144339127072138346483604514436572074523957370762819508552397587614300048216639996438652942026862261387261239189210331747532599453107666370173162025512254795357573945717772573299994408294502318862814069577707682516849447005731168125185437075531477451538709436130287340410703775989206946661890734254137086359108391946596951982604649492081471882138607741323389804495165827366416559025694874108498543409317675704771224095763897553805227722949336304895538564533432149894706848039119137290652006898905554155533243031923731163188125233652421976852111686535006557779517896958439478068841355580238886969526117498505930265166169164955137665030878145878494662904818411508342927797090600700640109110286799470238784116167105466629350652867036289429628944195069672896295155920930498954910957926332842227618180654136416031067991830271391819915032375849844532394627949198675243732823268324262812098002684005048292244216461935124432187612986778576577272017356279819923977589258659238556847586931462383380158052361546806612289662788842640521700793845257007754038641544799759677664178587192229241191089573536860006308034743813470248074269116032768619185750610648117952727177331892262612072063557621609677123890457938962673285031500640422504521216613332380348741624431620867849912390319647601859207210230571301644042223571619840296276611716993961521896470582424154829854503433145562613775164822089960528889606873152301627225726553168564638991640936361461006846027795097780009833153286394216869871839117443828306074125929919763977658028448391271910409510797618467594504217317806202218982888921175184347944244762594415569359303380531515292205826949130328898866574324090149577007660771841393851143950065132300001019869757225225583283105682788602541674068172146464438061973317813370878381118367342491530723924024723339143588591083165100091250120530639044648246690041875917978318951428014166322236663189202920706412292)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [149533791233,150607008770,150605435907,150606222340,150605960197,18724300373940215571797333712798828421349881735095232135182976001181129817701128076748805770417159,18724300373940215571819046165242349984415955478497974789975769921493032263291677351999399455200264,43162037289307330768059620097659913,8762595218031459531729805416698890,8762595218031459531729811590747147,44217594224227918884573400583509004,44542112777886345611356556604085261,45191149885203199064922868645237774,45515668438861625791706024665814031,130277974990531682693623483478663369744,130279922101853633253984182421229278225,44866651141003547727387346268787730,146230333710996840578006601321235223571,147559886304563577687085467508182815764,45110416416619516040888584421905429,44217990394058842542234905365320726,156866104848038585181989455003231327255,45435014256477161523720047385777176,45110495702818734796936891365200921,45110515512277215038283743703012378,163514354633383332758294205302717420571,163514354633383332758510378084831597596,163514354633383332758041972937258177565,34401264526974030852492955592594462,25963197756440607443559670334100511,1654200045327058284425657229750064537822536908565425830844344158830574972231017346518734705696,1654200045327058284425657108405621967284839741931533401517645869888684032813937483602259448865,118666863407388927282802149636935011375733346455919472031600683485187801466526089632495807735200322594,118666863407388927282802149636934984415786679305279677364585596465557127829381667091923326631590073379,37159692081219635016118158491751460,127415866306520974980292158548939595418558945932534430132974922078777902033113469107852851672426583077,2931508511770125558515583161382,2931578632419250345192301827111,29858083932583091976360202806531112,3169281252668908119266956416041,3169281252668872081673844429866,4437086614293784211702045217835,4437010451524426632295009489964,4437086614293820249297304687661,30830500677841897104213320446415918,3763492480381300689683561190447,2674044787859293618926168249392,216680227991626147812073671582868935729,3941850147122770305940413682738,3307889435804919377075756274739,3307908778618033211142551573556,4674732419752592854441660257333,2753282622960706511864854680630,3466384448673483194015612343351,3704068939906147500674024936504,2733473164185317259833700914233,4952064842608042356492755145786,2931567749578026538715247285307,2931509719957967308410813944892,3248480404358026903089242707005,3248480404358026903088705836094,3347527697054273456135469601855,4714380351965818014969986159680,5051104882929962842485103203393,4575694797429831507103957062722,4575714142308998702820923479107,215350837716757361802056450171237143620,4575714142308998702820921644101,4575714142308998702819847902278,4575714142308980677426222142535,4199315081582879438439014732872,4199373110022220940639400629321,4199373111202938668743985861706,4120135278462438794664872776779,280485769175771770241790212776003834956,4120135273887592216790255014989,4595523601084369933855959290958,3090043417567351111140193866831,4437086614293820240499064181840,4437086614293820249297305211985,4437086614293820249295157204050,3149471793893482829642153792596,2931567749577900431328611144790,2931567749578026538715785073751,2931567749578026538715784156248,2931567748397308810611199841369,3248480404358026903089244673114,3248461060364195340917863093339,3248480404357900795702069695580,4496476307207441694694159094877,34400878289681773813847194585011294,25962603507745050016945417319617631,281816538684205374286563181400411247712,24015492156778941549673108507726945,34400789156790314666822143133881443,36348603640773628055414814773613668,4437085405367964597072870511717,25962722369331634563314672255538278,4199373111055364716153771660391,24015492193046716318264766279849064,34401264525766285732600836907078761,37484418610013882726389100929553514,2341313509524280540927540774751361975096427,244597423605431251003163463579737822316,4679294938685680279166075935363921321985564867571954728230284449092002834217387823309086646298339105717720173,36348613619248818930118715507741806,40891863459698679883016460899718255,168823957093254055133703095283208956804547094123632,4549711394572603867728902718383357571207631986,26611551472501989533895802172478579,35374939035030261663501614721930357,354244615838900883189965544579389297783,24709468019660255065066413645150949303100282834624444753056889,2341300877963929563555027906908830953804922,265862476172014914599450145013847561339,34401264525766285750615235419706492,2373932095302306522208932002361829561603198,2003742094175692808218062955834783149036671,48212849671942667875250132026578529902007772162793184837244038,372202987712335879953086845153663128711,285803330275256584802972368094839116936,281815159054502161532197105648929248393,1481023850745019859579198114395175669470346,30830976061325863755319075576910988,22068687928594885456985493307167885,147921341851360716153284396061786803260173649116565598101699849636196365231680194376701856902285464719,666203901988615253606878296757211183473407854183120477488064097894300106155971110316661030108401389567592227617739923,354247131342993247830427383323773179029,19180949504507318879431666278502548461569086615,1481023850745307100354381416260042961982616,244597423605431251298761838672990475418,233962301564917944548451073376853660827,305740289611161948329642283204863235229,34887794776707811614198458733532321,18290428008263973678354594849217960592838432371580010597170480386436804383767712797133475026146467,244597423605448176703030374246794957989,305740289611161949215212099532488086695,3479275619725248328983523385117586881175983273,2003742097826675095729135023214598039180458,19983776343617473274592404213491803012799567025,36348613544294680244246560344675506,19983809010724697684683687476414479662195315893,36348613544294975356125141701792951,101028142846608019420924992286923789500,25962752094399687247816819930993853,2341268975356205881830385713793776831861950,3961659608259324773984574411967,36348613619248818930129712503493826,1269244030291975655258404663307678342243289005149394116,25962752094399687139712835882325189,36348603708474949747403141386605767,1287211732179677796200997457331281552425248336926643403,41378641290188386404907991969535183,41378641290187205525041505243731152,419653683948988516071245517281180492136921900516678337872482014426,55660805509654696436816868863805648613869297501200990381335310990289409248,50021635801813665382609997918669346068269373162834436238873830,1287211731689061390534399006215223190654449637381281000,391676690357924280350636441941607777775417469145605068152862676207,165503896132207437141383976840699057399,4679294938685646892133989639342057545941889213466885760695538515165613933064167295905490240922523768579003647,46605715477242317753776492958358045094313981854534857780892929,4679294938685747016523811087259999839747349285915966661977926700285955946505717311172528650220592448116200706,233962301564954213651349218352329397507,92806508469523131339028333937072065635894253619241945985193220,127620492435756392427979764662692222217,36348613619248819020208302120736018,3248595252310890292860302923027,165503896132207434928657393520369767705,153389468663318245964163757776021092383291435428610363319029930174499004334419810381224623776240604443,2068999877609126981555367684919829447742748,170156113057150545239565824215749498144,2945653665003042088581688901435088437089576,200727544564406592507241439458740344106,28559851265248772599960081387230508,2816179416145918096933613886721940931494221488484390665394422301442795195527927085,204715715834672574343773432228915320110,233962301257902770176704795057203451183,204715715923870747649659740058528388400,1045467074033716370396787690965065848853809,1355812570711271175772848061488188799849781,233962301564917945138945061923259389238,46824885019605693309526414030638134365098363782895163195122478509711955257,15238935661931459223632559620612426260164313033227050688391216309053094349382978377125,265862395022569459364706811967602955717,34401432944849288871359028661458375,173312929573678060991706309735867928461817903895372573212523755538137790061195550772790335243938968220033346718281129332779881934,557762065800725153868144096684257669928498072104168464938252194950040464996973799826601715739897113417189,8378052045180593364426551492106944568984451531532395222947134821978986446432619958014675473995251,7359943082175762115444289789539595629497239866089318681358867074498019274467770418363405368670707440202047004029530088285544335636227932172830977328303554696703]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2970313173080683142886641575273101840634892511244099352832076388619139787592959415463775245209104484794451878313546878337906705359472395483564986242092954915767840601931187418621499761471274850763626000438664869676056995438588000605139180612854351303549283244826985291627971378113953059695827973663749383086572834358369891980075963905715708116664815958650820415734607002970230076988873386527529877273426820508977025226142906197340009308939982669849010801471195548597630692181302136763150867710468219898048648630759943632066759969916640229203530644297167983612054287039083223839136604650878774353071838527125627227958361690388826298350745184713803988619375306404633091321556000808131286330374516244590435511681334578564938763193035465455158397438282796400398666439677734436552334623039091141397744056924102373013313367842721364778914879311336312226767340448993109917165540675137163827322810134956049739916878312674748360748349239843916132441162622631774454536084526810995278741298951761507650369193549225515362557517098770023009838491806256618108888936456427565418098003068202682183520869134673333099382632026915545757007811807785093442832846420323178472129790725969137241008845351033798410087794407769758787526963262515034620898973357371368820108976065506375526852744863088961179451600999477335721783255514488399658469689060972154352143378766217140018681039349927082036933980966377797351743344468889932293568470757925882753937848380252558015630687355014363852051557269024846718267366676843591282279486819389989708896041119438229796009712440458971717225674482589192836356280140199607523790336114294060238643535983387353209253354999628766680742166840036969748842525026814026428547790131732177007072335469667800328822674654968123696884646285774215413565375126444180844293784399717030962609144710922033597130476619307434167781724875525668065707016890021350751259979029557270735428569650627136126525112873321154820527636183201622261441232237971650607696318611667848265702397708840580643823894931074922797444904392433269561676346971139522281851450925502151901637268346682452546317348171253374090415240218126067443938095380843997920999218341791261702035897649237946722278135151419847025645407177277567918907595882217172460424012307633692436447542007709566866100838774834273327585163702187043165322646254763154484628293375504142890742419931388108120722152395002277657623139750105635283255865197390980600311647444545778212429967498060776924180004324638543409795672308114191197234054415409226412136573899776541601898376002368155630092564393091084922117469616134139353124927815193631925099948452406904316367434056516089069042974050333265796299267143969209079725877356277325921170948030343396313241785200483392854718833188109486003200446208613161579191493176423064634215284831380657078536336704412938540846280281653070172903697351683444554746995895779095038639321203352847193389584788395327104296121025266265154322051232027712255082377278001366957911178216134358937445676895840812887008989604911883619076554708792393876602611391345681653949435850289095479364944384360548316784127283798766840212933509884921640570220985343133763637331156101799132174877802360426789215061847629824352096812104359837030978987064148756521346575247193279826282908856852670071468089917836106350455648464052583796717122449469440515799236165507737430267338512385415644848562498768417552844325096231895490525358082352704785987299201823906789962448573465159989336081738693049688725601828004493636931746027375932937964239762622372168740005438288876297654229320457501409770)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766338759883098166010217387220954806382442467107280476,34238985495089327422093531833013853,103906158268546413774719225563571357839803433590756239388227992078985530264460318891575847018392000107,37159860451945310204367207345002257,2572472061417513197083709577534209535951452383298008278765979633460175727100662805832809760189221294778017926597992093643,571202995445045627240700515672191605535818728513614726693056734614738550297817384902793549430491782944738,38332820853851932410634069979747203676337798647822083310704267491665560218675495061329454820835032722772221597682,94528345008214456225276974345269343240767931151783487459881572566743240056724669537499251547586139652970459550298415050617875953114706033860761046063103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 626029533701198696728567423292323409182033249304259313025833045275598559316253073888843336498748074735587964024781883480701120487658561315830914625810977857221500913085779422707185078605552526418657699811880095998671991793807392643709072484203979447286788330165896917257062200432303547946137182889798885633888377461006530924443092973752133414078579892872791948733315893739196201368846274486529717167557802117743566798515706114645802527383283053202845156513275126482007865914258090051228210105478035734251688268066876759011754972496738483869432002939375879023831022727833206258999352437117393881158999201042009599344771186532268789960502815651168645917697857023123408673763729503172862055236611254932381728811241293852285232686866997325190797711900419831585860103508028432570162514469285480833146534538085103053787712826820537175808955713408941498580076975349151650818271835609735222218150930592251107667828383696338212892957453613563742696099887009838431859428051307934163300070148761303002899066788136980654533749164224056222777807303973367992364919169755829116756272783371566215930383488997524078271300149676242434623234684227438283226679800296580039056510364585248500609088306912043512200168339283256850242926048761047344146606290464651392274617096284647127629828646990320318124509717787827572831737767640191185120159698172057907518308471787597470193391075661314492588969682625403098506544312602236591860876479297646105348639717713172906009531657289357160298203087004421631335677529373976478593834639074594058041559958934622630373620084790145014312144198586677756136379754213343611717972620884371494647953755663163804856090922037364543027267598408140187390735444857298148828545355541384484587299800079640718154827553505066793167260408456445626994234773720921883338066849987818011253007815753042336559627931406563222378339805000365354807281317718556326757199875804668063987197748639916987544044718698844176579913563204857247217642393914376091359387817552458117086591545804877072919109523062780205664742021972069534637496731300751787061835420675107235358991405230014320361635430882882777365522869697725131255903431923263521520143414874133559405898878274824506365947165970797292292294758234335954622263767808826425657607057375316823626691996853914675922063966094357463347813205229486461911224562936469944091257821394404920753580217169973844438895525751190771845880161626444623212108023695214904210160180929987282994748403274712907279966823388171304568644324551248366770162751874343769229264122872706229962954351888365178410388149725105122446703477724205897506684031500354341669760109688281419400624811789501828241942123892861151191419776799951806630102257014707238943050336463482294901740730002663181242007108918431224935543558084101398170976721)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [151202217938535234039791255548903471017938265997717150882604159568089051335220434458001110599217551400,285803329859305104825625751834766809131,1341090720299871455868478214488672755377476238050760751,233962301564951795799709984695933474864,233962301564951795799655930503409702961,34401264526974030852426960467105842,281815159470450015765102546134716815413,233962301564954213651331188558778079292,334986226650931676194581820187061524548,32453905642403350847595833979312200,265862476172013705378482625205320030281,212690516020761455292179093841878456394,751327671079381300143742187551609514912241527158020172,522114914886364563749069350033482899863900417117364576576406702040866701237125801183031946843194294720289062114138191,1341090721102943288314092574014885427822098032524433490,36348613619248819002193903611189332,244597423605431250855607527588131936342,34401264547527393225536329593559141,180786690887019922300633359198328101143,24014927634359181999515117696555289,36348613619248819020208301852236058,2003742097988934372558052716160285760002331,3666789717468756055520180534594975302442822852179804280407148453796129,5268825141150053860269454465314,69726928154908817161482314073483429115590409651967760054456403039899397755644487887790365659180931363,4575714142308980684023291910437,41378651200962255605622576806566182,41378651200962255191273814338541863,34887794776707664004217072038156590,2931567749430452586125570873723,30830500677841897104197927283628434,1229689590383769420412165310782705046532315697540782575928690724072933309994336576007628810958373839280531,2918332036073958453217871385927123748329876,1039013191181097849940999259887144879021143864261342956305096005153484904791988514960319814037,36348603708474949747400941826480534,364893288519859483262943973452960307608,41378651200962255605637966211029409,233962301564917944548577176378059790754,2901980534962489597410538748409165874567587,297767842154857183824535649307485182372,2439425823195878592472441344927449115695528,244597423605431250855607595758121294250,36348613619257083251618719209003436,297767842768954025997386648549674228142,36348613619257083251634114519374256,2931567750906282192812317612465,36348613611995263976402144514283955,36348613619257083251623117523524021,2858420404312622119339607997162527668672950,348928272010818129802198241841128774071,38332784137711998921123657454297353471750204981402538711377346327513352746114627894577591531883559463826801924537,85178064500997042872472319033092063620190626613237173457099196,159521477289350709563507209665319049663,22150768283195457215260247317846465,1306799943495942995746915723315762636003779,233962301535226727747097546739365714372,245260739499398512666779906751748643270,2814859607507293618933214021940750292457930,446096283949101959950211533,353583896776798888393265819896591227343,11683460271360928952060639893887442,9024219817995733328204184073727973546354105955192607906259,26694028034413431390224431605914069,233962301535207383458027994200604154326,52093929536524157819354,18057399242704506753668976304922128608540870854432787549818855420902980649934718743445149279427035,138253991962742876746046859520825104861,19148843016445345784024781799430624,86177520097,4575734691981878789866722367971,41378651200962255605622572242147812,314022167656136695161411096900886307827806157064743687570658940700273050638077584519707712242381911263199959267252709,137187072486,354245183993966258135752028319805184488,2814898825899734948486219871193763530480105,244597423605431251003613933501154859498,26449272401930184010181749831211499,289791500574969112473386972039515609582,446104400660633770826766831,29938074632308680851132003371260403,289791500535351403996074101564446775797,7258713083013303670230472422430194903333420135508447861240,66088858179353675268031404005543874539000007140844163016268286,1481045120746316085681998469481095458200063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 30810259942841469989185010431318746803171846299899587708519390692677386511621162046440937621368896964778934846330110719545217146064004470695675234278047919853254100349362290090536748512268292879579047999269615523288529716478180626973819521603170933003791317591205267819402856154685956004742556042395115457672677253625220807350120185952950391725032178534863195950602039278969660896421157951063723588987272455172309733344541237524183389502841783832552702500895362651535306388920952220643642618442714278421593058629954052068965070498721160609478765435581194596719901757293203779972611267186254091055530071516443002307030411947911465716222312275691799220446652576039405753706424707094899141304386705112336702093705680435239204176404784835323727709455091589234760211894076310018495556916831262816560150522348209457885787459446814942786350874297259909150852833052060246187440485936156669372194431372321315783614452225575173324642678869924751328871433090692015478604705517923587775833929633067832239817992483952208892471170522406473245030078278879443194342201372584578861672989419896162603885441865831285872851413709613087879786955746963017997270731097576330396444777251979702399828351754296233212459503058815394224532748049086270088342169928569662565279798206147035991475769064763111823111785979419695679383478473657795591176483201728921161293596637597286346916530907104540518775979762432257887939026589617204928218349961901777407273391697114656269137946180233860351511962033969824541132271537472301413327702927915489757770557649839933550916086402346547035044368048218569166642530999805958785390111371099532612215673372341802343369725244017367508045841753002694819359642209773103934866768261717149802989901132475985870035379189718510420712275015498201303349441789481312174122319382552453743954002358941085206588698114084981380622639452800562633179768632227404911448268102020481923356073522576144351771673191146868027464984567974338568561439246897823797926130190742041524736861357158911174224072068047039718129349607331192731832570258682868876759752065098784499790129506134032990821225926014804225414431444511444538280662191997691996452146626789544349834713452622395012051147262096704726015950315713256740013812063767266936701301675362920164364465727398707798007829943306764637041104688605385305677788416599360100215865131988186164116686635678690995165983000546832973451404687779741964660497105301802835951316852967616700672122046686957850050698842428296055708577596617900891291038971313185651465513813934251666085672610011005332496075517652291457409558204414124507962617830682146951091952688872718011662532762194789905325685354972820879418008373650167647162960670783558044549558779127489107551907998760079375049942710020267475165806634459752086569352731054665182193810924743802731620859369751605843966887411311217022210084839071197719631140625308331039836632393100352868527178835864492034105019636886683289343463928757120740952484156483072900705248234497237005782872945255552861684712492162510854002300869581659488388746957635736657771753240215324079901283926574723043970011464747404768857060846189750735739160549080035283724656416745288986544963046445335648178776394997564672769526808)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [180791640716103037802978328794078910976,26611551483382321910427464744835585,233962301564917944400877120798183135746,3971604240612295381216374364676,2015838965483185568033564449499937298326956250369031940229898281883492889244310022,269408099157023010857464874322448136472502234062625288,285803329829580036330057194135986018826,36347989618887069809970807240137228,4437085413632196007489959270927,334986226591504509679803576414528870928,676054403537713873409948085315671059843091870879175665252241024491359647393164893012858367236742484756899483273501204,10073995642926005622892300516140630380183887409720351311043975039659153300675460981993119589055964055118912025,244597423575720690355480296143245974045,676054403537713873409948056785728956722861570351362239105985149481321212661791483674113388630438717106179590148168223,200727545634048443732645679314963470881,244597423595542238536477475687527520802,29858083936209869543314678160562724,206045106109543777319787973784808135208,34401264537855839094671104567024170,244597423575720689470036580605187496491,40567315195481229236941709282777645,2955855452973851307521149123963395243136026034092728314607910243722987218482037909224511398314813000469378750048559131973868517956146,354244615769565360657607717522465987124,42090562382727727665977216912732766292773277007698390623560322288044668601835209874470272248235234469208244984375,36348613544293647100473243922864697,281815159054502161532197105640876186170,24016086405474498940258565040118332,1101598100833398757870815965617958307343295824754350653,42090562382727727665977216912732766292773277007698390623560322288044668601835210604637011934328365866418016721470,244597423605445758851427173781705497152,24014927634359181999515119844039236,25962752021862366931282223063636550,1377018814961397298710094143134070100016189727008234055,29858083936209869507277086659189322,196739779833647096794409754901029821005,244597423605445758851427173776336656974,252563705030939839788697532302248221263,186104251956814728986137381747525163600,334986226650931677965451300636611844690,157130338433510667773913501818234581623533955619414,42090562382727727665977216912732766292773277007698390623560322288044668601835209793340633833628516744622220876377,305741506674584039602324779197553580635,42090562382727727665977216912732766292773277007698390623560322288044668601835208981915497878109052402048404920927,15553694617495236203648945135368602956367058829655081803341665292819568112022548377966406629694048,350936555684355638941192705867319155298,116932263533857540553524040141639520911905914100326,24989711416483701102559725712349800,24015403004542750683297541253536362,24014927634359919941346655232825964,4437086614293820233901189405293,341205364680191009810026644198398057301163951385734304896822890522428002357155453348063815745788092781683571085624133582174919285,354245183993957794326849152608494525047,180789044280397931634582743388680100473,42090562382727727665977216912732766292773277007698390623560322288044624000344812732173594641479886639409972484732,372202663164052316589805480618274986622,289791906767859638938543304787067804288,24014897915335315691232747059419778,4437085413632196022885269641859,41378651200962255605622568215616132,206045106109574001941288112178397485701,37321971167507476194809173950995079,163707095806951563424863613256766459896982276577930,348267877318712142683245419468543040142,37484418632987458011964156672416400,157130338433517982908890793244296364134971775294100,334986226650931677965451300632585312917,38332820853851932343900788306447969166398060727197452193649926133725816879808666846213993366828259308261378988694,34401432944848993723449451261205143,10147009080135521380387507171345176737208298964155235275159574932187401551869302095643506398206542064727988889,265862476172014913714006429475520649883,4199393661761154389335370635933,354245183993957793293813470082250152607,42090562382727727665977216912732766292773277007698390623560322288044624000344812813323040096715134419597363616417,180786691055417244786286724494137727743,42090562382727727665977216912732766292773277007698390623560322288044133367605592196790882990151603211201052515086,41468604950067456088851,233962301564917944991317048532981881621,2703702151933648721566110948118,19807908104719673137262905243004242722771245227449893505487042516684597857320659739449952488223179850470010695790939153129294933967084312,217345736799291555391817998925642702317115345429600199035582723892970604801944237297998619,26167211594339945744492882558304056750094085249164979386829270712469890702819199130399,571203542558132592495680940899262964075729955288335931307570000005777557163643505375270901637980490930980,34401432943640510751799977752795942,1731607412427768755701649485740787375222050358811774076245812615520008675502072739363624688424,25962752021862366931282220647488298,25152079700950013273931205525052203,233962301555033768375573541551139199788,5138008103360318318600734486417574010348300415978807449165078404302311376631349908122866048727525617465137967,87699197994804775352494446027657088993299960699702,2931567749135250637747737107255,24015492194255199235868844431809336,157120525751687781127285567955120602110585484843833,344805887039305545039685360949106821470398685247065215988206160183661559810824705901317010581605120890434166867467066,35537218124944732582975341588060989,233962301564917944548451073376585030462,204715715834672573900997489475398572883,244597423575720690355786573902449777492,244597424051107799771622916636940868437,22068687851210498055109441380162391,334985658654325046490164494525854915416,10705626403550221768384087141892484318799240028,4437085413632196011888273791837,344805887039305545039685360949106821470398685247065215988206160183661559810824705901966087303003231476169278096513937,41378651200962697913131583367781275,4679299420636222197724620150088878716775334524016360650594411996099861488411193084944748715803916929171823585,334986226591490000061138881075369221090,285803330275256584802972368088396667875,311059554472671179879322269063951555556,180786690887019922300471196623978011621,24461895495065824152245831499689423556732458775707949071781380811021624178696604873531302447539875548624329184032868844805096,334985658654323837564344945868183182313,4679299420636222197724620150088878716775401928823760558649255969846136671944340558975005579405020609982340087,766340951510980856289398129700028589598693528934587391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 57890109447430843400218174801274637968730829705920320155754892248109976093303909544641785438753959317154788946335149491759189402274709082965491544117629923420147871457236183873581624515035999202056060465140676057383166940275382205569518157294870186266840751166396236128196500958688432185700152536692074017478286061600746218675140855146682523525516025656728241600488594337956613164154858810102445722788756535216020251857416352366840461881002550095614860706683373549914595408684253879231231064625998579293921694773717781472584505370343165068349807552796624934862634527313214910106201498954947185032087751685562079884639140750141800483046341485710956622969914265458580715747879381917261225112258801476159782649862203033013944729499818217529322903852243895964331079558775766615168814793520035264663951464876759811235368853987325713927819960398374746220522244945947543260904609022582963075129523402388066672532416143645770586582622998570863079304313291854036283228343992296712158590853009704504447157615702753899241818862455470732791700397290022267543001342041554601200105857683257114291147365732903179353310886967195396078364092573558785613726238224499591619858965049685155951208435521695400536760816974260404660505749785961786480404701618452351263424314535478320900030265208575848268776680370012963993610675908849525258839253592081863158568729478416085423992159269704563114181370059527781331436700895389625348262469838949880733191222193523022269075190329609195545303471939236434327197226013153824031944625654302534260403052201682864782165108834498795039166177770600152028225532581374097611804822627797630454587714949916981092617065427377280031585729146405182769394996269829509267329479164191449853124634732308977906967118320897869828992920271862027383556255214220533864135414501813475480310156675990224340105416558140691136891427788393458510651689773162997945092046177962327110379879992453454853988925207223412236775068845610056880735902268234478022949963707461229367263484729804938099160712204447265337798923241344606589428619096116609347867571623515291828517186232186936012610070283711449030800068398562851597102597978882420955275484714414171420596457952851760568745358771462058413425677569202168654160294372280691881103343804449947041047633541466770151577308408564914741398096676048301684665306941012530752139050558007826266121756426026588107457172170446054845365291352709333520372336907802174957066724684348879169388702358836943157207929591379666093973467578879537259381285269195412566717080502533207939122112270903377651588319790086617441751327514196758925138607399053789331853534891324579245774690300942140613446734914724321145799097592759261330510110930954882479209836803890812870829414212592451339880387057101405080771643193696013230172276661921145176770605348526102432740071906577255740198449929693071168384722078812029794817457098308354456719013027680304794802729927018715385033979246109798803572088205684187468178537580903385977650634362749664166982647939888240197033141514252119525263535289727302252115103578507697085366638533999470739906834857574715452433914194631005701221854026642801775688595443439683411918077713864097503812990760042769315326851491699946208820290257449984354367002241409630426476214956452608883491116936519359006780298538094690900)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348613544294975410161736666749999,2901971893276794588750624522022908462210097,28559851261621995177147189905333299,26286993318060046896767398479764532,107672401642208914668847549764440535324932992090149148984908858,38332784137711998921148101886013426600286661112481518476606845266590415317300036635799660785334832770575681821813,334986226650931673685770576366206196854,41378651200961074599653096927501434,334986226650931676194563869560494890187,29858084070418344448892475129994488,244597424645315391850912349342062255384,40891873363221060489669272447753570,5457334272644284552495782787482553983604488764841840245491457790181769480985473289615248375720608039514668268562306669924,244597423605431251003613880717884824933,1287211731688832716795495031873921153460197619800644966,2177923469780758495919401224712934495100265,25962603507745050016945417319390570,2896650335486922270927977336381814061735275,29858083932583091976322824780815724,30830530399281401352353118770601326,25962722349988821341376621411343727,3169277630613869768457377848689,314022167692868513308830199364643638651325012809168107275013350825865269609631830025517646400345278336649389647437170,34401264525766285696563237355789683,265862475835275876673440246468148993397,2003742097826675095728249057026518765968758,212690516020761455144461021662589787511,24015403025097441221909818387504505,354244615838900884223001227105633672576,1916619174419966268948043147960866589941122,2341300879343272075559443289259857728183683,5620277838513471104152997434859958932336876937,1287211732179710479923571814735222447685150040179252618,334986226650931677965757481639330192782,1039013191181097849940999677795937905004545448874162418432224367980165285359252097013416828343,28559851265248772599962280142052793,351586728002387962581041538487933836731,25962128094038233131441306458693054,3248491284690277327364642053568,108524213413721979672592350405842613943800015461833,150928811597937357549422567513973652650002592580850662229232373167429437351137937995698151689260473803,2814891514334511264904423498508034680888780,1238660052619071207290725556119100828871448586081991655532640153518769992228438082081072428954786218483157,10397712944839732758694814219043663098028578043409517878744,44645776712785658217920971802039564978558019620910642642889854865071712021159903779908382223159060285031729700318,186104251986504738041974677508349730271,42090562382727727665977216912732766292773277007698390623560322288044624000344812732094361643262343843299729710560,972118945033330092300715209825771392334124476868851116970685206245843991178294627698549184197334229163489,5449923915134968044179806128178657834296633254505693681993390486458949221332996066883347439350471226200006119,9927211742985907636715762136155131401477807765317522977532264080514974739739944172451751943470928917268897262,2177924133907869592566920800272141586537967,343610791803286033674377261040223231473,42090562382727727665977216912732766292773277007698390623560322288044534797364018609681028498606796045963948563955,23059329904700641910780984190823566856069160436,359054658098656165780102648,18190303614959988051220291511938216998881139116844103632836775230381991255770661048724254720368122,69145772936282286451300701530386180186043810464591801557786186470686276246982958113698614898633859678997561056763,54455112777958980427260,211377857962374115686236509488436064487020338983106740679225900996783888818223921533918717,484814970777868088527396350,1426203646406363384273394834943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2212482370584699574482051271595244259470937120984411313215180076380400449953481174220387567455892944766300472356535878619815398138997133432316695722645956797263989442115908884300485862799247174240441496654520049891471795056022844327696271427068795752999845776301690683786537367066712806673953349428477803717938144340483477029781848521415991216377936034656816431554613065278541381514961393252720801418185837046549270258041694533610814745613324057752557346138965454741737447872258302872387752268498371780148055481840749754451602504484710637228008488727316017432854663009888641969707949409237839399115537333670551225382428365930165517459615247864811896033219830394822348028502979228927121992854474439320631590570047047922451190130790915914615818629225007185466607626327269252405678193800157174482223411235344994588503961165394970189632955659253547594658765622237129124483906210509164896527920454470943871396090170123916287775536405256007905226056563223778522918173612383584698143904947856736785776853965046309228110531438488102672335005372513119757548512971849175681517716003531707906743165227274735703177219737482680201274356711982977963220912127448547147436800461009355371720340240479530311250855954829031896991004846651339695439507887084758152063113164249835233641101662076113927178086113027007357332574486827447409019834841715697112697141064804711609796532373723951392236527318597269830029983992223524214015535197455010043461284887050913181281507892299329275772149421797603802499809527376456842967721818162991101234413782378765947585293152927696910342902181802530491045903629573684228049165377547497233999929202020699477464634407551292226484884567014534049586741878068889109549962309411044562724901337291447447756333216588761729867115912576736315405062977638293474990791035482173398892353421133327035235338177784519379288050721768283186941577840847368481560153440776894828227910196763936824884922869962283756773526268930414819169828890567629993540265283307712932894003441558464569560756801761779558767235543552049954811047482194962586616564670926182350445577106129801223813315626180990338776618569449479413676164377869950642562519786684126118058539489661591235851199162792273051037853183931059987279840253101358869316261292010591909737030787739527203784802161123148098006596815430051936759512101515434482614174561661586173037142852371901053036138862516504035948330641477217882813565213613849819305101693323707073267495643448303789245972713114269576811417797305940891295047309536671270758855877910233626775285275247072858461286967728530452990119295142532087241588716601406923101638997558020013721078706357374172174526882333272708003411865722847446934593184650881330948984537695915452401520475629336429605737464000995049685398466636238447121035601876275724740292646813188693269850378795641325733380220453868756493090594923770216022748674312845959103079238099539962919341781163428361645901348043909109734598400373189975591666147229148864770254557611852109428629040852444685613543597025190833490318458450115879160394887465357)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [21905774902143333542426947486850560,21905774882800077508576728058011137,23853123972656866553195402505592323,36835133924361464071286379633548804,4199325962653197797241613721093,4199373111055454801342875606534,29858083936209869489209903001542153,29858083932583092084409215837707786,29858083935002714665097347837894156,4437086614293658086721343987213,24016086405474351366305971874012686,2931508511770089520916028694032,29858083932583092084461992395841041,42090562382727727665977216912732766292773277007698390623560322288044668601835209874470272248235198440411226021394,42090562382727727665977216912732766292773277007698390623560322288044668601835209874470266202868230604316970425875,42090562382727727665977216912732766292773277007698390623560322288044133367605592196790882989708845324635004313108,42090562382727727665977216912732766292773277007698390623560322288044668601835209631081357004415189381841229553173,36348613619248818930112118437977622,32453915507237153225034192329907735,5506654725619777226352996064792,5476886125610784634690838175257,5546266388730122256313482354202,5506652307472990087516710379035,5397655544949697129464526446109,5516497788721093635854842371615,22068687852418981315028874801880612,36348603708474949819458535864704549,28559851261621995051026607250611750,3248480405686318590380841639463,34401264537855839076652308011032104,28559851265248772509870494774730281,2931508511032147689380639907371,28559851264042208053658877703495212,4199393669877974005338281745965,4575734695966591693565215579694,24015403025097441167866622859058735,34401432944849288853340232105467440,42090562382727727665977216912732766292773277007698390623560322288044534797364018690810666913213477741752953708082,2439425823195492343089745482477069460217395,19960248368332926362096460606610996,19960248368332926362122848886070837,18012681433662546104380550232940086,15903073118961387047561460385586743,17850382533080669015869946450353720,15903310803448929840574241018224185,4679294938685747028760947370919330996248924586363062403475332557219524854730648119329787187801327307143093818,35374988619123491063346348387081787,265862476172011286936547585587996532284,22068687872975737888951016173575741,4679294938685546743301227716589032406219507444018864588791177779323192160458644770596585815863969075079257663,19983776343622017019636671540078572498660531777,10147009080135521392621659151431973613213567981710487779282948162035935360813637461237222797911955606526336580,4536115777825355249546074103365,81323718504469635450058385834620505794188885593106905564982434768306750649152884366159412686959971712177765719622,163707363317855402327695093332853109212567240613447,157130338340921962499440171194290743612240146374219,447606166683197760683615782468577704922341420401486074406953393743,26531462011632269945290281665833466545089536531487255547063985539295935256295175724624,25802961177047621543695483450774646955098633966842703226594555885643846149343222537809,330041766593454182076882514,8762595218031459423623622881812051,8762981469831269181649889574100564,44461359499843887198057044671307349,43161958108293513674419926818987606,42918331422724727862468025071541847,69726928154910309495538307887046583090954350451360162742361975783672963449276019146148646245011398232,28559851247114885305709853414301274,10073995642926005622892300698488159837681634892114026692290058681677130859609992635445772487704412243298983515,676054403537713873409948085317164850804407692426645787473084287760607284853561549983400379575839548765687597209067100,984800728847886252752229897879882612347094704056278621,7780118508433767613009651750825090704320377366503545292860369414387828428877121304681264171010438504390958686,1269252069309309763796052773776183699364047160143355487,6669938462343471475432667843990904493600036108279608352352,360820133009094495587274269550681331614536200132767740221523320490235218388168716884304826927248135835754314184671255664665927265,108524213413721982187621044777635611778373124202096,233962301564937288689874613543615078001,889048991724709349664006518457084469592475979370536576,44645776712785658217920971804710868100571394640837282291559456207975502176265391322172759141477284695823781830285,137184648846,388070205934956382462779025,25962445012733657300747364502118034,26611551472500956498200064340237971,354245021734680964080414049705878724245,5279133646005376947520297606808,2824649826625991024965102476895083081485506029543958249375384864224558491125629244438082668332739875200402961725760052889,189560776374935403285670195280992820674683805762571253158663743409487718843562818413850853490107197951965227535697304252944850586,34401264581377316174745946485431963,3495972896744041673226151108252,25962752021863399894898354881601181,1481023850745346749501718801246537436634785,69726994941178294982382959928134695109173647074431698069736969168792689615063569705084420791029833378,2003742097826675095728249363271293427162799,2003742097826675095729134933127210449936048,8511596062155553586716665936995490851753744456287686297002946394738344118157336110438982724198065,20561984040458467506681897055743414843471929015,212690516020814654078954333288272797382,69726994941178294982382963545533204359818263560796274807019104706284903767924570834510005703255629511,2824649826625991024965102476895083081485506029543958249375384864224558491125629249883929767063540206487300487694868651720,69726994941178294982382970784968735634703784099382715557209585350289641750911433407099636028211830473,69726994941178294982382970784305952305838552770670621658310294749808946192427695973224184873845104330,8440646110386021295320316576000929760205424297142182076641980292645732906317212459576344180666040090873667275,69726994941178294982382968974392071203321106605699628335828401157922150241898793369121275735548468940,69726994941178295468072428635086389475371792673942624976609339276371609544732004451288741666848087757,8511596062155553586716665936995490850950079274728960325458095480148287577320731414939946805468878,69145772936282286451300701530386269114368344723429886860302673142999507558331181325651797202058377756281124527823,69145772936282286451300701530386269119796761474078375414906156801844531833396647163315026998517247608977537212112,8511596062155553660828132141402684931391363539860741717567780504386776470756863543888824395472593,8511596062155553660833559895585684128051843429783023963248402534917978372196213118139195323424466,69726994941178295103822011343424675447424577816207182542891390338638734859912267112822347205525479123,69446386386877337104433886906927943336748218516698548512757577524822256397841432661143567017568051908105050627796,69145772936282286451300701530386217244940783156422825655104872909661813568443516956342337321519612063895458520789,38180622491909012438100178967407701430977376144705289787985239127249931919465063286656368778742101572996827202598728923979478,8440646110386021295320316576000929759542762288036952925808962395314333894174548268242508179366753902753062615,60127369418430766856168427898139108593882922341145381472274838114831679947929690880225321598109778906191465914072,571203542558132596971772571789318087011262117316561377898017553149225934199372853731722135439912485363417,334955385490206925236615600924070918019137797349015133825467913586671024458566952519990042613388386893749634251988698,4640544229233920621873638050128362622908182303793245959194190631938194610910277591236527395432742556517072666318302453467,10275445003178078504611460212018551987527598008392787365454458105639676991951635899791514751591539927840562908,69145772936282286451296627458433600147624776722409299903687048645526182122931570971134091866842133937503074361053,69145772936282286451300701530386269118891473209262550744035914744901378958849540101653381734849689631590231154398,69446386386877337104478703190680657024128277590632564715306972744379671985906737286562269128658311237968683179743,360820133009094495587274269550681331614536200132767740221523320490235218388168716884304826927248135835754314184797374046955216608,102285483750,34401264526974473574346326309707496,180786691213895330036846605238414876402,69296079657097861202543362056734850267691531977405400814734237853413533876887197093968985374769437325712318111484,13202983128245516506623520665225158532456881918,2902234423838251931440130062349815307673346,2902234423838578786295684908552753237827333,218000531509276575306987840853325750022,690804753951394565622510681848387438226775968703113992361567511925499622779819301758772869167426113262919993075539720,1595471651057511637145781069908116348316134054427729673,344805887039305545039685360949106821470414969172208827754668960124295498252494007725241163660469527944308925556432659,24015403004543193477223899436588822,661284212562906434092835490640680959612912267816152529264513132285867300174452189523965387098155690015988748313009946,343610791872621557239770770623390916379,168454522594313792959596115692989394128205808508709,877108569188086326858592598543887985618277684290802119848149229355,877108569188086326858592593098039994441630826592665193215326002989,5279133648366686291943709843248,343610791872621556206735088097146543923,5120677323338031513768032313142,25800473008111698387069222691643191,1287202231928277182200142455520274339261030427176410938,2814859607345034342104000622520375800078139,850780495559677532163673862306247256239777602530764786899972366140,850780496270947030184113091622970377538553910440664842034571484989,656358961788357124191300610628163007887277300407344348431019595595370077034449177080452525129965642090950125405970241,168452381477771430566845769633869154943893814484803,4437085405367838472092169281349,244597423605431251003613896115611934534,233962301564954213651421284744609406791,4565831178013690097371721867083,2003742094175692808221605343241459750707020,666203901988615253606878296757211183473406044489946978361246645602346841182326394036677358709794465798218138693771085,21905774902142890748511584419684174,42919955717334767729382232634728368,8458994099313941867413203142963226058439607161986012112351750862450654659982814523831920978310704825433694193,134829235715175826989186813722765879493314447220727,4144301888539978144378767367750288408171973500920449981864276490187044129651730143066338043836732997936384311411235589964710868918160117278862781540604813989293963920646143]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 71305421118771174219865228832986205249220519330450085564358986532748451635056405131901803867201252691673378035426543189886031682253538943655879268326282669171193812064882687057646804814184429107641989779943922854725266318592535276369351223764466800955842536843923802703389331477795128829375479025278207642687471903197837394563846865397283198643444052244116644579780469051703843490528037718607856414429400315503103930596090284101061332276647242917415188666160770065847991082759734965848816333995279281814275491419406556403615763848270013701505294305606875156224415943949574753766878308666702741597635467753349632188388142150612883709988881904684357051715065085601812640695389710017550742844542026557136023777492214745468840932267404277023285568098761545725094168016724770533543448910202939471312111912466083121964605513335986744646706641947649083790342089476795520913612754937400491196640401357507576413065114673081746260605792542713181030854849617471633650668142172057270310815940916715466811242302730247024269781810525724526598254116087462397477422210543017163536703571866476703479838126565082824194994009047899302380350404273810964843442359472775661273837206766982812571757564033911731353639611812070347056311246971570386508037507003757519656462780025183906203981144178187508373109279632398762780433126051315913694413093637750367689640554622030768460688264466082900235781799724979934745900100906590213600227912027724078202369553520045922064733031578931835515767547806990783749200593799895437345779258198056416872562151952238157066451549613024656667008057386490475492507988037334290602700938818662126616105680946839357882851224141336414341531780645178170183636655081391167167391809836707657047890002081912877625721497601300161151193872334253855541423566447395644614725809001235286157394858497602602428664314072844124543534387390956237262468345185854754358897942999828653656738786265331472723547625937777942837233327720141151223855468481376315042736867407020415432219538386649626964054472427076536880738351119306682048131259948673772068676596714983644124574097842477377942147991422061439219691566967734405273266897625702620138954841382456143020976730583103541030098838244473686105758731931436934591462810299105626744664866916281742309472114684610000965271417446192236212082743518641315741069675194360524090990359555049914824544774077854772074935788643666816374455104151755001842430026613965236981186839479959660128797282747770564369171533826090906756460482070696642897273342839386852025195863066590937327316010820559285188521981197292671972885408044467906892342117226042312079666976990228576791708780450328014429369063370595170318597348545446904265741801490364880365882755633926691166525474589015386759219946502349742714367238779475944228187425727901870610423044783874368432170043066565979506355719014681806912150198592349867625178683259611520917561167602819373386290366403354456334337731210068184866231327865940613478085368248244606543895983000679856007933683428531547738540658934008901401972544108652858532033190420977680921230838104591279931676467920119370488986435944244469640374348584049363814936471793678881393054602440893879923134482569174129887466229864697665840879918677918605439346406213963914088122147014321643332401017988940197353483753088046773074218784884475555829774199426076983606224210312665036331213173217254317516119000052922615046023023616336726315340768681994287582788374509861781201316354890498092226472206420692481676125806205991492983776596254843007957304108562951899527008450)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [107066489577455947733575308234805715739897082639289666769100942,334986226650931673685770582966497190132,30831689111159943445793493015240980,9171381261204932511828412091348095080017296630266249027862,1379932315665032496883800639805377712219851929939976493,25962722369331634455210688206872881,15386820631308986535101581726512442220376627156464525826481089177349579947169501792333007077613886,5885453406939128413520407014505542391648959612056645476671,102284042680,15386820631308986535101581726512442220376970453425342789768754078466964389179684014636284088787392,334986226650931676194527776991533081041,8458996340152376193876905453045142145776972813533531882005212079122652429151849410871965417587814166262030844,11304405551851764321110969032589917750985769708967604363775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3986901973194441125910330428113814959684199588241695722725435686496926877584301976794383551642559357240025717797153561782255044392502990345547991973165662402061934993242630657810805982183971698702077728832494326003687679807385536318483589210699325649116812468471777888829118717626129574256026488249260551562367461232067346602038570633393156054037654492741077652918629119746398670216497931709839089026528532069796093515696844084779675062230539368950327521380404683949212892854812850606876834710502504505437779758399968974217849358451698043661503267530641790418978255864261832628769926868980518487021360118660432174562085239485376933822946723040206335562035446802455190388025228225356652845709691965374691728331225354317205549302903361459657515750241494566074595560112836392759086925009012339309279303100725521244029468432978297404630054947042417181643505969608107048493476962181410817528111946642868353903410301204707685121590546967700002350287027930051282730083428704029462047153486815554409363065095616549692936823035810230376674471865360025658203430313739593253905974157393501379925584336643271907264396762801478439982478614486540379690120985614410953712188299736648759299624051594285424491772349839521688216317302697149564346057696233839580761352049655471318819744561363988105078301175929944161307285683407226219385747647126672255817857077300682463133880908101363869861434848059909680941358139578963377736680918401964593573207246958494261060940198459265694282609017145845953107620335062551322971034846585290703374975447388202779914663648277529612008293754834202979087020886395745844181459219786052797018780855299898742663374378393960607336760134800807800114120322209929926352467271257161229730258421031295914799838891283581041907434920041012235509942668430519387472272572348732184560880557281578809832557031812843339575144201533732845392256758919515792408819487667461999588748199646638086704055326406442704825227631491505245204135784709285790653132339052295236328270018355079179216405266346325897664442593750832263102410708865657543925910755758139373980557660005084045286058061002246355339624558918781823980075612572185362284783967762523137217622531134420749156943716979409399662594492684052165260320657351298778811857413630390882707404809392746213222551243775829407077663740652809243101134943424780311593353141387593945532736506719545192580781900276305042717766066172707703404788119345486973859853596103239747097380479068945161500955667540139840554704462396370505031461255276029654474054902059509488751450740995318294456257617389332220505332943360831743820494475914440138412357797543235967375957620389430966498089675830335401009648557319925195803892832719558696283316062750397512310355801858811116162647664855620016986652860002598883066473029517921380884430106760085238707553165562568277225342667697121641707871536)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [38332820853851932444021105049496843362484181100751868444829583447991222879646359167696992779361588476701829079582,30912175009865967177052306467856940,218002559829465102988438688360074158641,34753566459996380427636555832741417969961038425321494710166073,366315296692171233885790781,42090562382727727665977216912732766292773277007698390623560322288044668601835209874569323168151679716320107143745,666178500078648016114936422481359419039171387524953108760794781247479092127773038557947033482478408546230542847287875,29858083932583091850219831359349317,4679299420636222234392760908187028428250483568949866680026941091273858957108750080498689610787139020958835272,4679299420636222234392760908187033856667234217438421283510599936298134022574587743728486069656991717371519561,4679299420636222234392760908135159000688916561888661482226707753579869069444380771038809072021446635292828234,4660468099328402600426615383705154417273904344555852605465189679220449377630071823524919952866374125242801147161018999371,571203542558132592495681289249817411403127897678390454635466370457710168924174544839903921491376232047180,563979546506749835658287935450661221992207303234959576599600654218415098766069636383401257494890655684154179771802189,4679299420636222230318688955518061684682482548362910064402443617948423557498395562793354394543320242908668494,4679299420636222234392760908187032951378969401613750413268542993145259475467526082083222402099014330065461839,446097317110909466358948442,676029001627746636465152619825152356527979804855781455585900314220032791787106411661590728680035638610868249045344860,2373971310124390039708249346681830655828574,4679299420636222197724621060863165678212710469359093442745015002313653001513132878592621979408105936812876383,5498034083021036387713286744701856743971388571031865875771541717698637435627372558418688552159101753387753018923463844449,2357306247030429951114795393636,2357312293725581489278889861735,27106119370226818548053492731820507716046077507565073948919975992119247343641850435254365730242967759729712336448920597144169,40288013329350044787306,281815159004983350592168292084633477741,69726994941178294982382969879128088471615863770387726141938765590310428637192735949976326770509587055,34401264525765547826800286557708914,10293795232944366616896084044873790594031219741756200414262886601712820312830122434349311026176075364160348788,1731607412427768755704299931595709441026026412168887909953223608330876304034192087329399743101,36348603708474949729382141777060480,1355825863640424615169384355431167407465092,2297891166231496493352251138696,45600675622578395652748,446104105512724192085254797,159524074002298770107112958941562675860,2417957532314413224763538237671416347994536770928942078306523744712475324379963347100824278342111616219842453633729094594213636579999,850780496270947030184693009000118460968403774504092543313112048290,210377887072838490646848163,189811662898563834597699368500894485650538828541484569837149844440295957623729416042720103951233787729422964947345934098916753361513757123246,2384862342304061599511407313988076168716975,289791500822561956476607513468725764788,22068687843956943137421666868929206,2874765256119610431114317113984751633769144,5620457525548188950950143414262557164762899131,149835186243698472373162404778153064928685175614756918545431682734116859847258058737385194705368752831,47371563053654512607936,350926332983410195683655685715863610050,13732465152881297704364014811889153839608921599601142276811,1742442458415276322546730273846432054682324,10973001218376330307931859488128559976902501081,14767376979867085314798589668500188,34401264525765105032823350836503261,135573840606,150928811597937357549422567514305111734048533485008003522468135468655328547986300724861972246715015903,36348613544294532688310568200708832,211377857962374115685953400428746324727880199506980981594993569746835395998538439732601569,388068877769407265973052131,287035709976417197777461829545090637910011897586543266361792899853876259043129474669675470765714328898479755826788628749715874532,34401432944848993723449451257045733,343615416985061271416071563395457950438,25963316598693233331240442138239720,115709616880,2099763927886437872923593253621,5437253912680417963442908177142,157130338400839574731567072427987345139819391394551,27259962846216918346885079880892286135080439096131807867533415192948024363247128912635,36348613619248819002176310619415293,180786690877116401986188172019386983167,2703769857682865580741826781953,426754503997075399563649794,5620392201970728390627142632929494509331522309,16458891953818143569227199245740157480716051208,363527818257259353848581314652383561793673345714189436095713241955679184729760988065626444283238443041826281978942728580836205321,87700089654342960473470415625929112378066974286603,16713943590071195630857140886217484,426767639664309891006309139,4720989580846064520493668119022232577061814560763339325968830915564753217036969889389849528030577976491897664611371033369,25111423198109535113332885581654124277511383157483258131882780,22799805390512310668826559359001377,44461359549411616743750903688962852,3169277632975053034082530239269,2009142084206316353665429595411869469877031,1229689590383769423895006606465049237886665374090328026430997727386061813264878520423612131399178840548137,13247584645229734153762334567582472138498614058,244597423605431251003613880717079520043,244597423605431251003487779927513932588,718439136589249073916065309387883592730574894490264365,16458891953818143886143477998843836195359793966,14318200103127936892524263376819500503204471599,14318020414761881342623731065165554527955428144,82523071483280090108919443850291157227421028114234635062037371788878383513447298872083732457292952723141230175025,141578684861917544822378289598755250998,1219691643706588112381437673259745670079287,134470283546630348015702813885984749691067263656761,1101598100833398757870815965617958307325277028198359868,46278316023663487127580860974780182004016521338949430911287259207490001082302116936851971472218682908660189149572102849930045,94907512945990851128053046230199615865190011927355956701335239590021093099001656678966223914214165399484502942755386206564560260250434904894,2060145019191591904061881328447,2060145019929749903983484871488,14674674404379469239460428492884139133164954433,2009110178921453277723011679075405555901250,16458891953820091007365321505732923084446475075,2009142086154061569830041111404025210839876,10705479385616975973548877980405090277009433414,14604483842678171126063670352782153,4277165383049877106647924143181968950977286587178120594797553864461836256803614508766732127898146151515618064106283705163,571203542558132592495681289248912785490268627527980118309412635727988992975837210666096010628578739856205,14901702353009220693012290433131815335291840326969293461990867389006430660370176062537154526388970145444804891666965494786951438611358543,9456006026617632002532508992797327201161814866,23139743209830981846395287509886818930015113008126373676594695240415981304145851857159523360576391150609392395420247114490707,204715715834671364975213941032007902036,285804709508811731431063030512051757909,1005761322037835499707536758186188309466708316197855664099511635005003583765289438438948720908421279359833,1053718575729995875105113833959558941624897860394656603,980554908393378670689491460958,216672439516622947743785463664003359583,20690355645787014686121191260037986,44217594235110612588481478073164643,282480259840127418054408643319870989159,8032388858218151860399957738627945,1154293620390724185637684026407258857513835,30830500677841897104213321788597100,4679299420636222230318688955466186828704164892813150263118551435230158604368188590103677396907775160829977454,21073691127132268110509758156577986254670473863453193607520697474758036008758382784520470072624651928057600004809730467930991,200727544861498903604052904536343159665,28641139356363991750923367729374066,66263839466624786080627,189999762744103641826122243552342881194195961357173,289788985546274739647263435732494721911,2572472061417549922181803252074445298610384835442105676652214242885201888632839804208966297930636478050730537883814437753,289791501119667565757524818067067642747,44045426392711730418368441107260904738102563492769499538760170958280666307149501572791116568267594706512977805746002888598396,42090562382727727665977216912732766292773277007698390623560322288044668601835209874569323167413683852582158705534,25962752021862662169265993107383167,104211184899235424753285581813734956164643686497636150426930992030218459834139718285543161007252013570495216276437404672012550419115875083139,285804709479109633116561196507926569860,285804709201811064316636008327815832453,671103750853197326016371161798315145590308657272307167263867689067304827580885228225979150394970992173748488750867334,35537307324328882912408855878771592,5051103673118555361937637221259,1306799941954361012744251547973658212737952,22342886072019090701120872376674187463290312107376903758983187647006999258578366342062,571203542558132595479802862529198457264979508185135101584103071019584662013776660441573704666021613380547,314022468434755028940882598279733407419647488152891330654090256582461935037320452354664711720988754363564582519284713,2572472061417513197083710245168687650437916117829172507716520691897181625694064268742337317178480291020923016413026821119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 190689419894565164166546718633218950889901310805723637064687749416103241081168231511025863842424482094739930975394823392213893849991921723694638038611960289069909558498466028734437775769141977736254136006910416149913616245996068057416678174796836613164800400213735291082909526569867464711996206769580057728569977416753416090005707779494238650413310773144433215728079501226417207375865947291225699449794712611283214558769095678155448999213062930132227381496453741294358526905113306707653126208615896439398546781125290006211849104839131496183812630653471827322872973275943255521677820721533575786187662923680475480345644536692665280553532509607534217135443369350265711146272066150841157464838624380398062828774841113271768755525309835281407307710255005029307044406365741531792251155879279504494163243298960320027548513095326879221036574971101012954857606630155932330446828783672386060661196140561034761638918393133659782065379758480078026332117790782926532926880187720242560167497373212259563763969597438273901840977653187277978678933660391719339358430451628018534355341297803052265618573926308637188284489150584585839644525411465490058068243749670318016508100135613880372074727753703671123750556856880109779313149303533891667222627455323189514560186702791684379821901154015899237500619764148110317280964904200228294261904279646744924999953542758917429234110174358826213370904721920838450206365031778223467414329874545333227677029950732205103368998617214942596164539650366892926547028192654900617932603220843078222253989696923396449421558542794324211464168336527127148217589940019652751204047360284141989226339022091154960125417106348577005306296783421335682645729380575057377967050059120667722497905393474455641191457820648393597936229432437113620583691146458617894804626153783423273054472401166190018301685626009100701741109289479243784485036490624738093573700792915296809772844271831270643829194910716849351648008391830533291339807052090787574053169329727426863981961357140321685586931445547347220055698778663443721514048897672543713535162325201859220960382870066295806199460009974113940997031617818731412641553735796867181045926921782740145398357302220080763188796523496338199788757156929065961211547189304050005053314489556524721165601527432048755144250821528915109887418303013904686790672241162062411413903123600500719087912174066741125205949796110280605634712756209355428699106011773656222352048129875180701108410721651042140932793580707673676799793928283710214129991961088618661544654924834550473847473828392572564107683109767585594651708453898572312982143201528558925813544881246911154662786771892722199881718342029533105289013489293969362337530421266303247157735713246219656206844529026009191549517443113660760928429537687391897009789492923006147777371861725942214050960952664459815895312037256843989659166288436758884852525954159268686153653122706184233466485390886344117374868719835652720292028602047897588524259334597944519431353801604052451542372137646028443632976478835089010230231017597706803130612366667527375664717206371704354486996999760119794392343960550333650269225155692788671019159460029719343835397291701168880853473483842646684090401841767297899436021496892215746852033369734421964945445263652178826468558527588980142378312962729238425965312759583325438672495745512844318504627037900197760220535993884393585360733237407073680552370089579632402308798897585545999524483404799629088583849189316278584461909205943519759131000572923747371929154064980752760939968185858803169840807202370951533172245164995832185870466608196650993)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [680979654312263183311482936794765038650310946716371520861727255649893266571869668605703039844446016957837557025055826,287035709976417197777351721445617977660897914214850329366256485482944590514933905859763474422056252120967215799686220380201133139,25962722369331634527283676212896874,353584626953448140462850116347560535147,233962301535226727747097546726480323692,233962301535226727747025482535372629101,69726994941178294982382928262480582508192390994240248748504653911462695115802603568791975012805485881,134471353982399876187390820819227768379922891711803,1039013191181097849940999259887144879021143864261342956305096005282234299787521845718532859196,289791906777763158809924318839562708286,716788044491838525673363912720115532169381831316811848199621880224771902295678200719009932654845601359168,2177945404801116462586411520497713007830338,3248636355788757190252242937155,10073617124423839120547894120094989827685860606341506424744390045435090720140120794315826461594753849993831748,281816538674303064078691374547804267845,278644593320595867425281739901218278747926050733860478624069801983688388486471,69746999837472387757603740423377627583632793890227191387102539015081556963206257931950582810953601132225039017291,777481973821247647210563716414917343663708833606941422625309798399388227436910278087150664900951759672893874123710890743029757595721243604133201,38332784137711998921070690539658973123511493782317344674152702721470504673892175758752251956965988261159738910034,334985658654310537019091834345407391059,28559851264043978941098753941579093,233962301555048275485426931488470639959,4437086614293820216304707609946,38332784142195863441019310948373766463062601543617278601337997320210376343333072665447365876718809665261405316443,42090562382727727665977216912732766292773277007698390623560322288044133367611573722861052839332463701090277369181,5138008103360318318600734486417574010348300415978807449165078404302322265667091397970409502043683440512050527,334985658654310536871517881755730978144,25963197756447100751516811624719715,289791906470754029067150010664579900772,921570136329438242433468261916099306944085352131808833627187750246,34400779250852296318503275804763495,285804709508811731578673014105018148200,1119553376611930238258924976790311678721527968246211945,13070103765463135331502226614322835946057890073998031693165,2572472061417549922179889340940665290648118821149280777931543112893919101112911906811899213665502808115997448226780325230,289791501060241607873256039778228807024,289791500535351403258168309819045750130,26611551471292030678585439728969075,12721091906644949310703806373746942891191856261918475393912474613063776835222133579778217896393068062804591830619800375001532033583392116,233962301564937288689856581540302857589,60127369418430766856168427898139108593882370160986196882255932187503837820216193714167996305298338960192533800311,332934946894930164532674389518123091741307655844580585002625124283598007018874,334985658624599976076242709947388536187,332934946894930164532674389519950816254400453669990413931778572437278433584513,36348603708481443163462066356266371,34401432941222658986463332766328196,285804709479109633116561196501484119429,22068687892321207279888501615797639,2341312177781236247344510581603462275343753,855727453299151705431290333532192108031511412372274419098173154698,343615579333458902830439810956124038539,199442100288539236274224226473222305779458353603678895251910468200462846754202075898422669,941986671073048572063879070445656477574544,1807970199607833955655685651728158589913341084887140252487331697388977209868620726727549812799393649150493398250490102014338031265170,2814902813746090523622507485805807757534614,2941483367563356061683125036442,108522206243236855642816376481875316316218940892578,1617181325353625562015612283778508057388453,83127399208039939369077506932954694400036901923125506676803181839563777227197206430079159085413118229124124616102,1617181329004489001234741379084721761723816,24544275313399396749286939520360981999788254047633187426725450595319948409580368562352950295773558380165296332743043734152703]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 150081014871071238447273680733585812100932309951266408039276727753335587117822340522696205348952665544817438037539281790302644605260079619317244292834716844859075303257060598883397307034061075047251359272660972039102918870804022464748791557388760391651649453977449753066440719285705099858974829392075384426110225573466733916412883751517135997466513375875835375570215324939136505907578628405612776532222471481374098077432618712749979625824953364968021369514185570927286112475362857275614449462803077223179416519450476318588879725554393191762408026716182128426465501585392585866117221969865185782112359393750584964204928600666438539834263895115798718015790079719829283474809805621297288289107455542947712383410645051906909844213351743344289775113803185348017782731421971309922340239445965743026574904813351950991077021665091554112555149354414192809118847225041653598380475229623014822870165093538466762423591106734158270879924818327670886316225342656565231452084622077490223450523524139644368857032537526203956514237728961762271933121398022962560002790377780008142493746806954829254457777236825987782220258639980432149876332462985065765215595071469727590521936595390950921258015897416562143408267568207787144114524332102417675787373644429175733021322895144798806685112163480972607214485610461580838017495049281513816326760474760260749002540961173916758253403342788962261811814839777062913979816829711804530765912075301778955753807469814641685949711077982784596661819459040548135993368156499732908147483072490441279969979596252935167561516448381457235000361958147566943515688776006626315851673775916004791817194760002114680865815314155103030110602307772386233364377703475002842476488423910538020630930873769768929832619350738348588694082377691703106634783885572082440077270869769341735427404564409503855104238213048356470040213033905583130280240480198807842149677591102520398642025407328605527056705285670961701180429490393023023044559666879437949494094027257912256170332074631153960095487229608464106320515743613995941878234856953414628310250605516314904827760151861576084057927767732186521075946439955812675910742554383023002184101874684384548794276326198637981116767559407395933980847556402428616483364186408688806637082617633117685576289712535637577548630961477735076766007931744500833684185758487155007228749242311543392430744779555834986331393630441130439223118640773281562557013553191873661975348979150285721125376643920957690311698236613206218602014976902938266125286539958036674754435797415096411210527996399933862762943035703598183225047567485601106044413553358514343041375027286681338860879896326315431183844348805940068512397456249707637200963060767220722758520143970408491034826898169260883963580923756134407445696237873116810970589107645448302254892626835440570602723899367275433252273586023928075371202567638216675503222931044404100607132858190535868796984016312097795244105243472478978457123835243771767378388360724573503162636216980137986283221180732506758988205998211538)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [81210194753631473245915861847678688679585356406012313992512472347858313911520186758300412152662566448,1633829685563713423558445051993203125083079643066926278394506577891126205384747293814395348535,252563705030939839641123597313348871946,93547479525077501550490223402885361119782365833097,665273915421749028830542740274278319538640814496474038360137383732531036418841362841552878216665563768742,5449923915134968044179806128475101867884310282500098398203585361078365790679362567298306796913571811005933530,282480259840117746647797676485285160943,65475604947834683064742308569368793586643707762595104605741632022720833471835680578238461435175689270355245236362013936652699404022111168864987818076159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18910286572045263104230602563735589623956350662732824253613548816347463498938347678120770399169426323352929500820753398351822322951900500504050481299604923564112149572364760618434152680771171013505287706673749678311184101856257996049552109459354367361993502831337438889571814514180094317350166646238882394492163719685783718498026330846040102699272511027823461443989540870451552736248247189787023415042056875191340420531026090472380570595358299245177845871039904353403484189873855015145245303090930919540283146445916250607273131242318715086384953925144083218036900468591406537476709849337060541782900893902097364346367509410730834315143455744954661371985481173697974139331505656374234778014133804566656396103894173277561712354678836118715366833839950456362432197135334458006201618926227763481857537135157423847040172408184604555704305763011384472409629724105435873697258550926243080610192037238342768160080709758399078674761366241662162925862123723248559822592946713437555931214796173569936375708529417758025217821349705252741327630138983473472633305188479332097705482742544827833211458057370176348853879399910449797958574897347034350557096983634964834821445071105181609930404586271249642869701744857586530693330708420894064120625768712716604986789627698769989358240347935121599675580115552746722144035267390930606453336920895904011654810367451136974511366723941513409574927217956770528312054586785774691720768346796002020485919790723808064745193362228021928933017219604460290418096845536223053357871519809932236940083930032616217795675728299397308536688041619381776203104483771238636712329695534198743591108462404533630246892105028087070148242377797647270488719003327434887805943817890971710929190048283433750684624113993065614851422109004824443747060208274978969839320730001749970363106271051306904010640415619442098549362628617545270403352907759191602508618997889778861609056186890230293004689711238745206238963340066166495169591349197503593142469271318143881165459599516634122546445919778585766092110496746635298298551354683760912601791716900038750648850387214550272049831363952943279722462176746716182726990865124865821191436388596408505934078682853256306797103418091622164558470701925749060764027482351404470523826888201023991920685342528207964704005052910716041608868395741457377051160548394107270523487561842832413376005770593482061559869619125790532305396285084004377014003304360645542705452533172482943107521937515521177406341424050920899278937593338087842773537916997245381477907475681703165202394187838378391267417651808123681658305399983669887294563897740294277674991682193093803798757505062224876134199423562460047050361958491651259394334477014281349294989875961798207527003310396276190417470232594096344415264118670612881565823809546326991571996517753201363088643915735516011861685307549)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30830530399283615249898735058954276,233962301564917945138836955728106530864,1655299685651887890159782656728240904864029639753345077,951961242353721698303467523151410579632205129332142238855347226288279038745622489448821256811896270596152,334986226650931676194527796782742382649,204715715834672573900997509266607876154,289791501119667565757524826864502843451,2674044787859239593324167931964,204715715280074227375363577874783807549,353595011656118440685056017081438382142,5138008103360318318600734486417574010348300415978807449165078404302262373975292016203779216700823740786780225,38332820853851932243760072850200675950966630492557643658592896507475046824420421132901366845119681925676322105410,4679299420636222197724618267846762201045731261298540485683044695401372306333983651874153161129850101844518979,38332820853851932243760072850200675950966630492557643658715502144728041933482677164169923033812444530954341558340,4679299420636222197724618267846762201045731261298540485668078186947637551144925109186365753821725391088363589,571203542558132592495680940899262963994840241857731992879404075555131537086046143864685370184056386463814,69726994941178294982382927355867061034526396711148924912036630316788517680988431227970840270334961735,4679299420636222197724618267846762201045731261298540485683044695401372306333902522235736931098647029111433288,38332820853851932243760072850200675950966630492557643658592896507475046808086867520696320597549499166847341275209,4679299420636222197724618267846762201045731261298540485668078186947637551144925089374487355779714434656741450,38332820853851932243760072850200675950966630492557643658592896507475046818975903262166349010525847375405306193995,6752631129017328662774752396710243216669082173290192840331766985644938118197590402938261995600344051072739405,394058394784798644055034161074286338726748359666457813853675825427934030259026958087191433368045786707701730356865102,30411318518869371326919642524510237821067028215424900352634852337096397527570764796261596457592200741579061665289151637989455,249129521306577889910125711560787868230181095140760783688784710345494692931228109490246448017381783107079107177244850108292507728,311059554472669970953502654434776852561,265859879706664532434231938141869582419,4199393669582826097960979572821,40891804034951787901631410705541352,36348603708474949729399737456830704,233962301535226727746971428355734251763,42090562382727727665977216912732766292773277007698390623560322288044534797364018690830473953104047962413122824437,244597423575720689470342842971766302977,360820133009094495587274269550681331614536200132767740221523387893394703184710407000212467545470334826373450115224749176617281803,25962752060549764136460023461882124,522114914886364563749169572206005172828094525600087272050454976602128393830215917014458160269008356679296733593839885,2923872924840597328651607569360796778834190,334986226650931677965757479436548843791,19983776343622016633375197667468509182659307794,29858083932583092084393822674921752,3169277632975053031883506985242,1101598100833643761174674691135973478435659705649768829,25962603507745049926866827702446463,233962301535207383162880075824964315596,3169263123504034410500541163981,8511596062155553586716665936995490851552631983509110966159471166288051970618596771269583707417044,25962603507745050016921226989840853,289791906470754029510015992413751486934,289791906470760074139114065559625017815,38332820853851932243760072850200675962727427150336746237659595543530523680973339613693205076151288784702205438430,552897732227297751727287663605410263676701909045692831741439636232325936998139720756974381373167053551212197585201641,180786691213895334169277583313072433644,134831242885678234066250264449675252565867868826097,542829093806449887855225330,34400779250852296318503267751668211,223313615636208995097682597423945199815750340840430373990525322478502561020966162332232180,5376877839217897913445429997625873806757398751795535135583514625573944110591381394715983361620684995001420146920883595768,656357160199333251196408628650085369702337987032870213809442015994067410760862905594563561494022586707447560777345535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 77129098801324278190735511740180491121358836921913357143831956074422699063416551677838364512237442866731091602552835499606646783938172128624591049282818748292242981342433674570300100223879663920866570571832511328007233396713538563928246098385465418065748434639654242779899202480084910235525444693960854799151673692236044005758668182531916234199747595903039552490243430654229923797015401512101081614179412392488615823841563647554604798418773149844169134133129916954208575474931932057535661162449537634603584865838888150675888852780227688977331583563342580156630669177880083979944550865688107230792662228915678139461798205357484248285420541621335284818712006189880255913064126623359994794402323928598827917717252311363577576974798436852523284455483888121384622563231261628799866407929075946475666754819424259688677258336208480451434775858713829144714107694099259752245265393410802183485592742442748961831106697560736139331675791485469986920755463630621511382628371191271256572878462192242857299109256893768816333412869197516824920533646494811248428128609197660932127253543683357264373862712891457907368182219529833415659574114064939366989222993312812788501556987850801141574978698901115011451759901617931614175170536696148777616914001731409837893889570091117786442272741549271301984267316423731682231301998504244186483082452697103802687520235563855599585653799121453109785918625216602188961167710972416201361409838675187939105031111121906938356414285777432421028764810895367708887494792083566318794572546193771728014336159130083586310400501834986274009639190182151778072355454641350682225242223984919161009486631980594982697586143205764892350500233961937585667062962441363051109738445557698821874071907355064503234091622781983875153842557185404875944760502609386863975226263832288420505023086184416168587496986425896264063477026346380613440426955761749426133891214793309648818573199695433419405743932729146221910182978634326066720232626935579185228120303607507585935557924643492692879964358921396701656533736314902496064111476879947438235533285892093244347661440250691037033517140343221084914847738692597932300502419296835568493712526628320366605037966835638494450278741474261117579848441140395304847224178245487646551254117825206223811882139655963348439905562975606765264213003141980575444574100854617929186927378067555737559952289097386843463817184315304276631689459027883769260595484100457211799434281189400016070332852711237208837101572908209925784575355825035461871316397530781487312797849050597402640699085437230191985580550301139265149726970220964868098320828861093980321519479700203171356301174622828028330279466955633509509671874675760173854993240551283414233404949485027181553903080269236377467659253366232185912524594203436729047261520735402729622618456240715714793058066878478748856059441192349408410692706589628281684579612812021122319756044194753595127169805845207024134992334005557227585053325041596402685529049564115419460672087969646036239118792848631868256303229737275821973583449602602334112316392030736079581296593876)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [34238985495089327422093532638325346,1595389806252153703421801825166832420255186735115381347,23775039039284600272171848396552009988085754470,24345959507878324740505887020657007775116828837553598585655696578339667935439316167273,8511596062155553586716665936995490851552631983509110966159471166288101491851078040275943052913258,199442100288539236274224249510889053354867754848517203679119922121441241565135497462917739,1782773906576925186282236258924,60127369418430766856168427898199802163616867754809554242863097479412069832645730732636878439215980248551112419949,40888108580347525053297802847176625734758363186780594900365985538529317087574128849488784899542748855043337857646,60127369418430766856168427898199802171759051209472466922383332298605139509734207505727072275805826477786996517487,40888108580347525053297802847176625734758363186780594900365985538529317087574128849488795780613157288036165331568,7339766774710786969747122546159559154526723918596847980955338757601126391242643709335493862330009750721374833,609280296867303923566606683241972710710143494409033580129831813849945620682747084688349044704796358060658,334955385490206925236615600924070918019140511226106633423798153531632165581407263535255643564108061680863824599689843,492563410275784842085731761342052961545901568514851805275688579708958399277171345600583353742107368440415258111224436,492563410275784842085731761342052961545897045054947348232522031471514880941038507370785935771283319618333268210985589,492563410275784842085731761342052961545901568514851808567501163373499978724880691761454945008840201204466381226093174,334955385490206925236615600924070918019140511226106633423798153531632165581407263535255643564108061680868223719942775,492563410275784842085731761326138435759236208098427642999858940356174447055961592032798021872460092797071738345204344,492563410275784842085731761342054843521224059746328896444725607502176206179656583130764162752215131167830234928097913,492563410275784842085731761342054843506399053821163757299200667572250258692874865144998723962223051991094257944472186,40888108580347525053297802847176625734758363186780594900365985538529317082129610978783495761107385362497287596667,4991224191936953741857641949118240446137495506198803088423582219058754524633064117766955374221707159648971388,4991224191936953741857641949118240446137495506198803088423582219504780331596555672629871985908905766606187133,40888108580347525053297802847176625734758363186780594900365985538529317065794061496314085498910375874095696947838,334955385490206925236615600924070918019140511226106633423798153531632165536805773138194397281036625261681084488329855,492563410275784842085731761342054843506399054373343924708501184381195234057297621475303957245318174865776211447097984,523346227616718028970324761420292041791617600126214887507932670027720107473528825150538183497906066212805888748661377,4679299420636222197724618267846762202481375384562591093464306096622378379025065870798860048208596860540136066,454392716773027690348836441227631247365788470889705018636016417913252009701258183202971149559041632432084568770718339,45191318283739038639238790670101124,140904982957844818854110675392664808069,285804709201811064169026026941120457350,4679294939232893486452552606002657038948071477490937434874474036367452666946119191801234543934794503710419591,26444982706127879733208150676313611582096600117639213368237749095984261254154264307694073801926356391406582644900892317428360,3479275619725248328994404160306048305324993161,4679294938685546743294762028766964492616149143349285238544028901632414807892427468860094168535163996628691594,44045426392711730418368441107260904738102563492769499538760179186205408103602344604512674309259522931325480171954138792438413,1508504949279436751151018612036491775392513364060902629796870700425330876313254225038671726297362411805920947397962695965939524020880,94907467507476519434883266163930339802698832227409841627791179515438651632898889410409122227089803798614517836952946254510387289364730325651,29858083932583091850206636682816149,285804709201802601688288724543343110806,453163959367116858466262258954498735384151759973539417276305740134364329689283716094220719427376776741273321657707160,2743954517935775131538355002769988960412799067964265541007754473853736336234426299895931269896592699171822196194843667097,112496354532402129203304231190930091179697918961329848215579290,34014232583082358616608751840467900200392389016911309017167114818950376091,1269252068551100783196661989536552886299556817265601180,1005715116232775269830709745350217196651464542999018431273569752170579376419784543608382983414361928870561,2902226445225170931660717053682197175839397,49585583558322320362893859353021100432493227078988260998918359440609618639,1368950905103802500032449216248326984971834773284617968186173048467450009025272899174920355909638853932523225795203282140458263232532436595354365,492563410275784842085731761342052961545901568514851805275487712453426025492728600339040708416792093066192409006812007,38332820853851932544145497359868218407286538650438082697283095275255539586186214289775833157017725019822802185135,122767958524508699808993404165122296096729292318610208101167415587149710414980648650389806711115459559,1829385139291824087841099356002325640541260295295855431598405287319194461967005984405921573872,122767958524508699808993404165122457886028980370933743377343551027786673688789015082214831474591509494,40891873363220765341768491141442551,36429673882246341224712476596775929,4227351172135396195198134517155929612212308212277585312662251416758813688195623914300574999885382633154513292277490236385222871808756403686937394958368325184237600734555135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2812204535436072935639754930808270854602040962589188966732207242556025596851684948888398948118423434052138504450661567536024817795839701130407206718916797119866471041568649961416453534072044194466120642516632260913275156579821573886419234463164231524758825763998279322660934247606142485346210891882660746424737211067676172593348525993292391595408743891544976435792624840971340555784388808361446196694812103279960967949453698717263686299680435078867558107679440477102751156998832520153092262101614078071120174976710307886398050530882116848477808591104931263173944289980663501962746136469272579202837038072386256891632593634010100931912539192711816458572162638852329452604412582499160932768496052522644262189291555895460320846080945357845112643502368377554311997566650145059493499106164436820971093096439490752395959004987184999758050190838283201446475180055822520711006049717205292024351088418124454203453073801361668149005460481152569020597028251043520630800394502011399429453483003146074690323571531822488433286403300216400851355425948932665217253122757433477302754884143806516935649495861341249573767130769706798213109862079493550638432645906831746778803771330060244658083929011163019303307104815610090956168223797762807783989372193110819771230364483113628512151422242448645409889157799414566379140144530637962546950103711759450580823031814667844944785876638300854871614331352073947250470052444562108055220435500920830554456463516574778335896511822040631479250160667765691232649545638129262211542013848046836689539061140168244169419622212966877699225610605895053836912546436918242299096212289479257435923221751116681396215938847464790799697259283945006577563627708127056268324293315075771332915824445031097507774763067430453411621914493886940575138375820520861666136860017490895179934604668064092224937880400625207394188434607182994703321109592042676775899350594526761648205655111222113161149024200357483741018989268592954508704863727131494850952770038719775482001784428092607501679547413977505542278519889796839934029822314793232024921036439988736381450239367440169307666996994985646907136353009273348981213224021180574999623805171209686582154007367698872925438962721887128546018355166180531695759687621527133553427612242965177654638848477544844235723207691603522758693037479326766290398527682129143184439817303421678506407957496340033468507722180701668335929314141095011115552856419592725010983560409288003846679313119771286125364771062299354826368860754760586451794150069319421484421875543580788412629038042753482392240115865224983575013122680729950559091645203122953879030804545763959094397019714143240586325692829983589864218050074772655011391877568257124413347912177622613689237631070330467809710750580402349126051181235123070196014515376280418191251855982208657359909636803005673320277304410680827641067838608882005016404330725421276005000544135827726439315613448116017722045603590057811445087662682155843560143148954084204356303441065518652566602022351583293219422507937042072130722167952680760338587930)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [67494490637706816885866982068302261491244900507369747907484456699126018181179858215305099797366169392669345819727,80719390784191736598303393768723781719049939216265699907561640415715582153517888050633119912148426058464955051123,2754041431522052118216698437035625725546803136771284168946422526829494619670733420192447849512327209644317945603471551607,362233777773610000429938653224065444984,1508722766652401781602205733273831968061642146607541596,14986323062073815894652515156875280285245274941236597668599538035540736134641192462205786951626106,233962301564951795799655930492403625339,42090562382727727665977216912732766292773277007698390623560322288044133367603598354886337299170794880402563640702,55467860934207481732035698392044830000706600450403444657716847889801270715487612152171338813414416153850520120704,34401432943640362997688000956509569,689573441257757239241186245501750835265126928782141975943823933024087148442205105656439798099141079680941229059714434,25962752094399687247799226938994055,223313615636208995097790443790623285523690294246922536889313280863669349964185580874083720,6770979117945249234867638963872659912195629937793389240443951158423006679136427986637115605336626701583625613,223313615636208995097682574384269877752759926238219287002965493486935633854330595497323936,8238818232178895002301051135551214798088881220847210209628632190712063713130059099874050239516290718221053370,122771729892916280669478308812786233942250478881028963009166527079099594996973117461542995002331868654,36431407021269160280214605781020144,4227251663361951090240230910720225615485358826070848912284042293432059114178256872704184376908659367934181997425420369153396737523572777994104493490936332474573266327023103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 277613791773366859145962689775649924788362139749158373206595229123318983513734422009226641040256225437338761830973538855801090847816143133776826559032544210360188893662296620438814394900022185497618562368328632823663091789120117575090946688972964823571895108029941802029957971034243054835687491861535520393648694943055426690429400489826740346376659411342616222621306697293055922071911532073685737935774228513695882491260059036229767747338898651956767632144440036566779147600178721373674143456169591511933665065496072199631310807468761740456060878375985860764761510106075656156436357385891234772675118330380730308966351043059474888358764702420894718978106456615914291283478303749594567859593810923384878571031408799865187126340745784803092166668611407147659128176300445686169616594622555076971610065562020017892837594659849982514173760389528857015826550919291852920882299509093699191187710593321425077963521867014649964192074540703401141586524974899312036504060807273581473899643716004023010658657299190445543518214575295330934860765290794566308121353716139373712551114641204136412928426124848884073597124811471880078122495882998760211614530638378979761959735026927179826710858129919434039461647561718091215510945731139951046512998273033890974442480807029584065631698406674829168599870781807332099772194887966914502786930856624864910611399777584688548800073043995582636282581511733668788500102321281858325129638797390323258306217250378540546715208627117259359183744846773044009737592767049786433558103306095936107359913550039641858058887188045728565030359154490955689467189451362022250065439932790726906861951070183127448392733461933113879749864138128388398983040113515129506614750907031557733372264990699656732128874103909146584595083977744344552726838706172805315258116125512826927904788758642480245158506869736255962455663697024553093930976000449995446567127380995234774744665902719199494935966478167129038676362857649879963469350040000317539375965593340568498193552098981547607048072326260188377077843203483813201181566459385514948592844898639884033121926184296974483492324091302060751176246381488342863443046616460009088320816453028153563802600648935785555130152149263858164226736225984256061530138825984849163828932084842622013185091521251750661732473009239508193003435462920642369766795573286084857805350769155380580829517173777770666880872703429385153535453380029982560413132087804719346963605963555453388110980843094428192335504442921610688105224803186715985090551106777851806340340616333205171703041959847436322278894059764885591296664372579644273474795435362019638789062046702217084861534374472797731563430209637094358645113143944071491731964665525085676054401286893797694120532402180943521005414934834623662770375930091060897624258692017494349178625620982583063308036947314909)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1829385139413307604327699604077838281114333503237628592787599960434925994700268352936597368575,719027789234016329883921354989826480338104123773531407339931279797171422370574971012012041875105375170306,213360565872881845092649681326865559311,252573197228347327122024266126348168978,109644454167658007962603266148466695460219426322934284044765026226445886859418071840557017024237252377,21905774932366479032794878293683994,117296211434146744417290184964917369519290977791787,28559851261624356414425221307576157,87771946927980509019033368531240354260952211884949103886581069016755177818939634679600775660377845727,8220618067497650313943066010117687516797102481485549653093735940540464928828363308797066288063318999039062015]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 559491835583669802072299897170069315820458815714515807409991201707946198938491549190391411224924287425229157213464020228039695715139201943660798871049157379821366050682234117730208250776818089782632104989411704169299660407952777042599370242404391991309561277027539195618654398074345223254521218790866366834612681333815143128932604484274002979313688747955813870634509835682363791665475495973307731473339397426143059634694623380740078677086096268856689801647147705081015509597172345400427166293461391864694571274464970178146649391042502371653441759794877310282755916697736962968213585274442997579000561075327052879969539774878311668270784288994782047037251686105270122915971230754057023077207709222295250041845312208028170975083513232329858668783989619595311927963506603224883665949428394887399469303868631622901535407901905358644553848203355872544847572095762731429408597824312458960615098832303265988452048857751129225197398368995772231369710799714159963854818587696811590037444176215747904295633743511179633290300658258006372521231379502208745394890402324459528508673887738902954427567219857465835956657289461940476659878050682039038766350266158153644196687383127104214388933595088608908644330037467144405096222178241079423641456244449786525726899772482569275351011880571758533462488448407443884570445841262976680866820309533333138305940940382198352708838511105560779241603079033551538591781447264938025373277245423141241125118296622696297084382552932328209709299821046482511611551996779159476875134404570442951615430520312837289329272798455797664114059586635618868509096627079420750455706572253859632954685685687594397427743982382198389682000440301357691507941506649410863941008291342968911366386643929825891696382195836818146406011200138439591166192971710484138679073365686980615455378343777744072006623545967892939855856702073619081692287411452482151607311019332446243899505542345896775213003749277942108388730287527402319230307157808377132650066387198375720803631515779197297663692582297940892717179143528271703440956865253598192041167184158086714167763742860073308033892920009862083649371318439209062589972436705701589400912501177557909925241655353571359755113981291723202955047650508163132652296850657771816548377008136032735961735037761619412107391202404509714020632155139580030260619077748313564909807951772364858950887164880837239519937981058966358792857161948242038541972384170693114744871155695016057208198324774377921785360629133043178234294755063675142269172303727796626877647931198997415881351055623527113298417964222935915679583887182793944730355354106305270285156112467008621280598744368151151969660148711496206431760118094627007018113112070068476353597019089645137521578053051702795962299317126716710180425926386423746621078135304230822635975256572884)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5376638963954068654585991346101184660412910582613464299165059931430745401745097758447162591797569313539924213167839883281,38483200975587119827938974717278757258210770707502958349205216635031145304562393306418537601868708459261613682804,4697656369090224588371456874667817048010963583079059834618186373084628972076188377176159839689880337024921717,4697656369090224588371456874667818857372785842883721332622928848234898943642761976520076350395012078110879862,38483200975587119827938974717278772083217579336635804425413818047903756332695722838180932288215667035369086496887,4679299420636222197724619482259401687587826189045587536961357447432637084648568709293212332658028786391036024,4697656369090224588371456874667812523778144400225810578216579819824007699047733120910897327704820174752428153,522115065303202436682525220301620161637503145585821237210723514017283881520882125568523746748241753224692811587235962,4697656369090224588371456874667818857041502033047315286716914946240324364941263290700520586449429685505994875,4697656369090224588371456874667812524661662313819897015423188452762870898914389364129751952005845361566527612,571203542558132592495681089139373873386271932579925927819778756908606230054195698703340107820812891959421,571203542558132592495681089142992376174952873227928411955679648751663933229541810952363859539830314741886,571203542558132592495681089142993259638931764439048448120599162718181522383965896339116313384039770861695,522115065303202436682525240673473776726196886210151244639266364988174995298079011466619126048207886076853559211700352,4697656369090224588371456874667816143495734804596951063813338255649288535319063396061556739703146771594195073,4697656369090224588371456874667810714858087811699538447996396674494918752683223225230107846972833421072642178,69726994941178294982382945451252440953950696548313314669178657599407422781214426479337178600550019203,4697656369090224588371456874667810714526750067160257084919939059075447491704222720277084211180070051109777540,522115065303202436682525240673473776726203218369121584340404452466575963104556352104748810654857391613314096382980229,571203542558132592495681089136659775384969343617343505357116011029441475005833349686214410532645045907590,69726994941178294982382945451473269855709768193695753641741836021009628066403890055293360048569430151,4697656369090224588371456874667818856157862798047119340903926571245720022259730198538454272517209437220483209,69726994941178295589489234397648195626690404055629224658458842819474544841759888065889043029940088970,522115065303202436682525220301620161563390779946638962342432281650032680106190274339427011828564823131010358378082443,571203542558132592495681089138469910256769501238318764090340555945589009760001554776681843266846692847756,94907467507476519269538576194601611667818054222694120862125509570960874212265869400947806672221831190426592819932166924337293000420347719822,1307903929471679166242977507845037471885157594459148912624748005400204381960854156153647640792,44045426392711730418368441107260904738102563492769499538760170958280666331095840837199155952005687811682913153961255833284825,344805887039305545039685360949106821470398685247065215988206160183660829060006041115283321873752573069282328411484378,34401264526974473646414918148337884,34482631928467132635701941041377523,233962301564937288689874595938543907216,571203542558132592495681089131232021201970146956863615434833765348819444474631448246864836282274117955985,89959197652763520943405870758357975616431751198508982371744144155901532811432021017601359425432564192,397742645509565734193312233,397740284326324299370705389,397747367876048603838525939,6037059560828426351152176277524222249510614715644354030966689977544367606377481852094441093905701466127053307,89959197652763520943405870758357975616431750855212021554780856491000415476511242283306115415115149820,349989392016435062542046089143872410897987617807080956724763634628456943423905860509618985233063361583462878211665009803568198143]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 23627332662681177425684234685093847820902747180182972654342934867607333577715796763837056764264934715779715723402584702746345483613944369680546773725853221942285464508447195893278973326074552805990256874514150621207203174570044292431117880032540189109410958138594345360142265702301053451135264583949314424219880658293513427590484188023022045356738713019961268485191345518326171529799381402910829514180410842438680319852252915934981103412658890305978622913414815087756058088835060989459141604945733669497916932975033280348143499241779938102265330725406188989357068442698524392812020251916817145540836038628318596146917986605366264734508235227992188356897547381729841688841967406106522863325051737668982789277462136924187184001443950352088310225061041948676167493601531461121923471578982661401601804758319217223516285722581190961814316593336516021603756499832796673318425310389202750977455791436400122580141535847600106465882709558236644441520930156176699950036805764484009292147387796549811483724920636058308506222106164600536976925381644545388549382860400761446322840904868759335723272291733472456426837551965239824800313580404178284474599499195280522081651468538821280557023942486123208690496597758965610391191025024895827132609301847950268880216647343008279606706356762227155029028622121545884683861542711903443478686515481029492514546903260047393579806316160457703573772712933455092707613612830239027648543270077958408751596819322263548140469369473162999748277787127502288843427562086848101814173619972548267833926698089190257090430601354007354885018746300466003061368633825222945893965223914734114606440096178070853653172644516348267530229195493963411254183278792488197594198444902802313396498391622797716555806312102730620141090884242222589787560116279473410154547582895894659402710687846340315072399016645318090793397078677541673058185467835723085417563314442140001560873305912819592483979348301554536838222034099190285109741268336902186098976633324136721824497844565263091859547311568777111721624112657493607199337916025855637747416227873635313897107123104530950540376157461937583029264888104502532295836809933091294021419880736584773262231893470948228143643610240607478319678642758947651325401561659260973753693316016069992991826442406218862984845501718961864156056414597773929570441465292883151244156080600889805248223499315142745488469230855853029564367736782301784072511743807194626571910412509981548154394944383570635802967944993678300927990363867507416798026640174871389559095438779793082429872255328697251006361626060296801646803654904236492422916099743282166641738894968106776238583269667622302587327222733959817046973276335177368852728706363807608873500132545857850047041026091731530788182595976790132940175339140604249342681150507863703371549272582614360739265288431439546709305450950183110569072087052225834247683479542003816692134946289936629203891120117257285987593940424974846338347070481325931516)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [157130338400843564443795387540773098955725361033895,233962301564951795799764034488533234344,81921844586571939210982807836708391795691974764685932700347510859138985216681323500178347522635954925588571075241,1340496505093030943623272638859587522461981088757803892634926252589874482757067543452581999293,233962301564951795799655928293380371134,42090562382727727665977216912732766292773277007698390623560322288044534797364018690830483627167062126850262282943,44866987882458735513103107973296832,2009193922394261207295017991806457228112584,285804709201802601688288722337874260682,6477411295098520081381453889273992783773669619179849256605539786981480550332487933312904219816165322145247952,19535299220393714620264230009031294828643732342704740394624916930427024656313360865230297841380581664797732102234085377434684575375799042,8511596062155553586716665936995490848941210536028921498051346474460766999716559094404272340710288,8511596062155553586716665936995490848941210536028921498051346474217348364237142800143519353779089,8511596062155553586716665936995490848941210536028921498078570394502771353172422237330076170564503,8511596062155553586716665936995490848941210536028921498051346474217348366657946134597353345233857,8511596062155553586716665936995490848941210536028921498051346474217348366655289803450739169801209,315254382392009685630642967108762082481545504896544134654822881667006814553266350831564081533543711710911127523275775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5074549493067983190873181844469408858617511537625372879690703073719889661964984568497068726967354991811101462712451746519007408898725150348790224766170764483266504077958188074895495735903868607277355898191474755492263969219513857876245267219718748572509249937292773141705443754733749425551016377292982726367826559629344765491766441689545369497873393915672707722611382355219785226108902660947306311634873921778609574056743985667402693549602191484923327277046383280082390798980346493144370769267219369563973777211519780378067783983212959127611788538598372570943458828257837784132199420147691135026304324557080813623059894593266052082629533543399520822542175784414946266879325365961457302530023433930452262177161401936501970446039434793837079081371197764894379777270248349801970265323886964580801958431094994275038068340248009291662271720920467689462220524204096243976874907358710080841438489821289902711489184703636125359329803457694601816477549099600091040247786178780865426966524150940858859933080008817143512252060381061284466102072234649189522389468629119830481902072718531101235017562771986990873316488158126903051836526381121021784600482843710269794806992339220822732908790638947387728108441814487435160091635066173467734353629174584948506592094254526877872995455144516176542127253059916870040286682400162880255454055607669829798767469193680682890973276703260513812432948365481920188846429393732658815200392745058296706357629691238187896030433524785312060565734450398044749343325320572594542506005986372870541869647039819503246661620716733705452183361226725976835766506022574256300945112133970322514433601181437205689331011361678938161772661179179028342727753062765750163911064312375741150846012189525764411393356410692570344520090011493560314963359627567034527568497163385089584209108142487819222382872290567257049623821721463537487496846061255040295777230460297748444077329243608560937623914332541955664489795120112529059120208732923983512736763230335991214188796604805922451603856069443635912864735331098472189726016138147886551665093377643045147841200333252544344164352264504450497253986534126451621251320767875016755132537702007485323668800443572723778706017613709681513337904988463038212691793153052271286008332571414187525992095464000355852548515776708247228635081469764523352718583379359663704663216091952746196754572629730907046329788260318608112520706656980885607517443339006729793442308111065679864819985029604606832380870080996302305077723536081264126085071467626439422592185267726150869758016949166541899752487940028932157515168706414056500880135925843484911524057727130703591356785881890296863117168807858527761344599550508496215359837924898957723867575199623623043853039197472890014672727153046046911004969703717201962475634489365290740930375513775004170372263032229430302231192858060315563048192303738435103879838005767019639694600640)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [157130338400843564443726053226871340547427756585999,63885037550868900020791596853002033012677537074100363552329304440085724716608396559876176804347034638239565722644,38332820853851932243760072850200675950966961803347174192891370510304090320103430130335805381664384347944322708501,4952056379684330959547406398486,4679299420636222197724618267846762201045731261298540485683044695401437645202353327408264499563391443630404631,4679299420636222197724618267846762201045731261298540485683044695401437645202353327405846647924162185280992280,4679299420636222197724618267846762201045731261298540485683044695401437645202353327408267894088579973252232217,4679299420636222197724618267846762201045731261298540485668078187482893561493271986009812802102125749480829978,571203542558132592495680940899262963994840241857731992879404075555131537816361460536075300963676477043739,38332820853851932243760072850200675950966961803347174192891370510304090320103429968027010950879605745370347451420,571203542558132592495680940899262963994840241857731992879404075555131537816361460536075210871892451898397,80569084058894211271718467010529264149296459889012303385253139401746184278240961512279506673214669368977470370846,79967857157704109965378759977751193870288285156491773498352072913033938767811621750752799729628168581001295016991,9853441257835905346472582247158664760626038033708793439569561058081775807212324246634452640807143549010293792,9486481479277493904614850903910330850098587635441868459771546843779868147038166677343249672309523439161553954,9559873434989176192986397172559997632204077715095253455731149686640249679072998191201490266009047461131301923,38332820853851932243760072850200675950966630492557643658666465281307374210018345247804460839276010787239287174180,184143670566337494036989576664610812425843916511340653051375817923014022987457791142415938650579615309744127526096682906858664997,571203542558132592495680940899262963994840241857731992881231041919120141603987865535908855851331186963494,79967857157704109965378759977751193870288285156491773498352072914860726606048607473531890596609059517631385678887,9780049302124223058101035978508997978520547954055408443609958215221394275177492732776213080269411640286491688,30411147036412853064985187879085002041641716928865090107351539641180870407173749750814517883559561387280274071725858229433386,362855276481361493003716889451167916920537278834503563147770083767830472280390652527847577884152355220369766624044859686935180331,571203542558132592495680940899262963994840241857731992879404075555131537816361460536075210887285883122733,69726994941178294982382927355867061034526396711148924912036630316788517799830674999367346660650890286,571203542558132592495680940899262963994840241857731992879404075620467746756311479921958610573234020660271,69726994941178294982382927355867061034526396711148924912036630316788517799843973773768994330872230960,11585384217220924225307870555722860828787183774839623120181964409174012782945071609343993847203110539890764814075190470645209356310787121,44375954377106854717844398761277290258016765834251640148402495355917869229707151863425344717786001882228994821228577029207090,4679299420636222197724618996480991988691680273413197811805940487280469874230512654691114937544201862773847091,2572472061417513197083709577534209535101490274263303920444973123429505887565508759526057998271435832533751344465629525044,13993059674162261369165123037679427065032451765232495568427275255027851624794086033045816027830318249018859860192067086504333614164063285,2572472061417513197083709577534209535101490274263303920449910239923978318057228568739955861056299666383374264131364434998,5376638963954068654585991346101184660412910582613464299165059931430745398821960586764009613025787967164114406382191621175,69726994941178294982382938213363170455272201723997031625367916358503518026698197129134807931324314680,44045426392711730418368441107260904738102563492769499538760179186205408139522767051356000159571652810613909420224100339659834,334955385490206925236615600924070918019140511226106633423798153546598673856741491686514839616035281995113033403315259,1552867664385369788904273238982781114647443391347470140858456373665011820705826852997347646822705993553549366600213308135438538617916,1191613929833533018311541676189768223021749930925544701491706372163874096850761170135247049883533227177021,9633265390700858481357943441209664414309567794748638451690752529500631211107829705059730859834681070102623294,9486481479277493904614850903910330850098587635441868459771547940040025856270817328796468191186892994226795583,69726994941178294982382927355867061034526396711148924912036630316788517799842764847949379701697524801,5376638963954068654585991346101184660412910582613464299165060935816089856396770521711201943643077044127754900212734342210,69726994941178294982382927355867061034526396711148924912036630316788517799840346996220074052754191427,4679299420636222197724618267846762201045771704510153099718184876746104775403250748317499939997445279598097476,4679299420636222197724619724981826573340081863274497390570104439768817818195197628686936770864806015579305029,1633829685563713430801082643093695606181658482312260196733586070738125832404936381535021544524,3722385135804642839337668126536755178420539153528463512666246495667966099264601867501812712379082830214924798097553994830,99757478178645828038646971660450570450421823386705,87700089915679817700605974364813734154576490738777,55467860934207481732035698392044926342439606587759551356812289437532799187471428127873500620735101066340032689243,69726994941178294982382945450810702198189748166792928352892227627966956718909268010844157804802061408,13384332785133133332856248876978487112936591666755163854655737670016248954249118186960758348297335,38332820853851932243760072850200675950966630492557643658715502144728577189499672543540805958995678753556053210245,81921844586571939210982807836708451089384289436997224419552305311784485010771346477117627996880664797264375559302,13384332785133133332856248876978487112936738804286749984169532702714158156684830300382117631210880,13384332785133133332856248877005476679288890791317104955356080153611337040502846897358632894182841,898207368608240666728516737435302022587814370787805612419807666116797328861044379444728094875967207617982,271466602492000390068710929819215869288243761481808026222552553734704208600187258404999117564612570273470593676271244909759018495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4603352203004152401669022750194443702150267137629270502604620667032590586977682704470292980795379128421661448788420335062597202087174244048325649802112307623501869608911588832839214703442165509653935392167318361088503707134587253268426282500200255366754385993341847139214749067246229082854042424156833138768897080339542506600533795290258300044156625870017753103113159565466032828501153434193542569397600693582653364558338101943937838876283300746694873409211391797332179160811028732750169230896313762792552022821968918358721142202218559772902366189092920623841096573216541464871795950876971626679738217222301692856608542006711029571711997616044300599485489743802878138697582488709078833444819386674434289911796905285583543688256423535941566852288637255142762171365599769673932489691926161637569304281500416735289811378504664804110737941572856337051878065128203834575173002467152461863044346094861252876790502730719663020387327724388160027126268471177413937558937722582139200585453911543408889076233315605782632920916987645395086241121479832711503680908730769615895447943204521079186012965851880446305451945266505179090612720520168881929223758783037743198297814889275418231446325103796331978831903500527839703029135979495108040323259069372021031292917073972696968763239076491226833968072386342976855843787070044239756218918055624966844945630421246556260274242583371125869619243856441837802724842088445058472113412190380314663755159317832183319593005632503357440144445749150810624993192598134049576836142025967102114535025985788062555876768185043127108720005547352729533953169590309107106834860883059227559954653968375952778892064960996422465275417277906895371979514361966784608184552437415769991718925690794329080706934943429035110969208387187114149934367645126733115235283379797116305859112491358049291148000427871712546718486812892793247881880269179203462644317841738770290438248310951422350599289804643266115432363489584883011958970096106666188931597244620594986173124281877458532981575550886468898261440471430519656660658952974162482597709042022447281448334488186676517471896148207675432639377437955661502284714553040619458294731272854874826375607204779356710256291263927314766440727889524340096995350253627343156890520593211370105966772541825246409374458106195398007372842011407735031626149766751601553657537236253579957432530064102788421673100108645518621635345685673030479265154404118049680058769847437874782181951435511593599438919494811337130110558743287188414615379288515586287101833741916140855397405417196174552045246432291686534826760950002745718228123035866053247508177018483210965633640705331465994303027681435376160966088016199451963187661739152825071822821264599306026921871216701886442477770144926605565384532059208955742970898453589951663053808015450809565537877522423359346457511880306427761194384869559421680736382402745012604883431006902537327041511822979521096420868875298026028465884690655464398138493653948243640968106431848354070056387432201253707644682406174709565463521083975010671121518317667284)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1677031139574368070658978429970021418710537,1219691643706588112380994861314590930646670,1633829685685196940045928817990537977653392537445698712726530477296905389922988029142991222415,10147009080135521412992018550452310246461928234879877431258157339559342116745371291261711357147212056094684919,9112358713291313168066205464909011970087837504755802551245173614029631888744430949642641212553065,5009572180864874313950528516280657141663692776585383706235773429296616472981041182829069754359536331809470327,119487082429181561622279527075121688770843273387509527469579164328889210910030879149239260659016906678,9112358713291313168077061304976714182696693998285987165752443668186642094351063619401651769685947,5009574421703308640414230826510803385603989068328561458101852123579623132751090383611231530236550915163273172,5009574421703308640414230826510803385603989068328561458101852123579623132750846964952785770212741962851792873,9247997939987117664482849165144453852345656773273326942259824149153627189603217871011966121348526028018006011,8631832099422163295520402958431774822505221904487508686847]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 101021104168379015068339328793964280757286879722064243943551792991392410236422303416596345639130949834471430724805681569322329846758896783142269709915758640704112784543905614567258296336257643482463016308360253979491794338870883369720854004141247851742412123366711983071439850154821041192614567719462389915116776525380149477549019226438782568794469047511306852532728702764498413935353128958710078192269546675248982475582662667778166770350936504479137350078951606045727889356698727498843350894376616049857725593288822066617806468657251089820766032705334345564205845797395992015478143962180543846297745628871975229048371112285310752663489356670178812773270885143331234828472781818822206877892220663562738418145445901920560938902129758337198317480394062406353477079043738217973331902130703633107001449905406725837777849323738434860195049556845800499652233492895984939078812865333770794061633687150221390528873617002461868815386569304462686763594036430526389175414746976018453121350619482499822607363059791248767042402312494428572005862458036008990093484446180138336666276590892136508816752850657064824998360263472449385929167139395038012605935031652053357657292128321286528957730594106657468520017233584904939939394252044533377797935029766384574572032360973627460845287580193612662549228810010796875291853458303438985105048464021189621545678013720062304839217750510269510616155988697837005041718021526926920715187277119584935691448736755699742429048900112500576623465780316070432845429300582309427159442842701633682924416785902716457143053047587231694981550541733960896148034237795522987592637485404178424379355326318809763231712969562257168455419882385672612482590969446867390583732561085545088837090051897359745960965352118646985935003466320591090791196552039203227887161218828810362782774126610966875912790051667401766093093800777316950768396204462454675017045889387875335568969518095423762394438624925108691252054858409177304362807465021399536623089391029912346433469734552852443537083276628614132703833683024895287507674594270113933999916389216326112953733679277735637882871459423935362895024811220990077909915637010435127770879545173755202083959200494439225242989632888347370055225704739992344987580167633010142880933585593672188564203258728598102499056248715161480618415236134962385558695837399552586058468010939258055203922989915227247180889141780876464244316855573383383901390851662484030590517880484402733436197128175660367646058208046996433763992422705087940217282466891620175042162581665533909291225302064318426857982764407046038299839120513504014751975537711035174641934061038608692148079459441732398876789847742223178241505328975777041460760554580466824349146858420304104757298221962995526433787125458944075960967298054606233295884473283502246319804205656646727558633123529220)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4679299420636222197724618267846762201045731261298540485668078186947637557791795383602439335989998078373509160,291111202716540207683765021667406275857385834535016659805447782555001124236409857168369298365307258794648129911127474842424686645,38332820853851932243760072850200675962727427150336746237659595543530523680973338234380397586278734007486682085430,4679299420636222197724620392774262799394502756565552756448608187518789711754579966184080565901450933577037880,38332820853851932243760090257788982400304174129264883168363918443358797323374728107607585221874108250418332153913,38332820853851932243760090257788982404827634033725218147495820428456581165559118776616822778755694383531347261498,4679299420636222197724618267846762202481375384562591093464306096622378379025065672712735660695272663413798972,38332820853851932243760072850200675962727427150336746237659595543530523680973338234380397586278734011885802338365,314022468434755028940882516788843937390318636995032216851193008201209301883120181553152147214454125501106552467208254,38332820853851932243760074343263195739467217609559650505272803102924912246459390119693686398647286988888466372671,4679299420636222197724620392774270941577957419478232276683427380588466800231353056377917155747680169461135424,38332820853851932243760090257788982400304174169704802164606474914160127387741574388522273816146601798957935999041,38332820853851932243760090259670942902312940345673949847000019178736549159732502320395776161606481011408065640517,38332820853851932243760072850200675960013550058837147907419650582389400840662322968779446866603946893296334387270,4679299420636222197724618267846762202481375384562591093464306096622356598957712498013335028322291715772889160,38332820853851932243760090259670942902313492525841359147516828123711913582488832625629059256729355693361568266313,4679299420636222197724620332080693064896908933208192149283316279286777282217561497301946648260162574998419530,69726994941178294982382927355867061055919161208906637034778387794231721743307544750366534919222573132,38332820853851932243760090257788982404827634033721926134044900354503349013467696362380230730647556109559127980109,1414231471828726090639735706863540003566346702507318510631391813442640830413914971550554541670273267416741061867218181935992418711662,8511596062155553586716669581360206415095277515089326124661596500929020937786901363814451013335275,38332820853851932243760072850200675950966961803347174192891370510304090320103429968027010950879515653586322307308,126595647284726349890600605493057140702123311814341696313877504070801305213999295562812527941263669486,571203542558132592495680940899262963994840241857731992881231041919112830363153955995874214015143984085232,38332820853851932243760072850200675962727427150336746237659610510038799015201489493576449513499048256697901627633,38332820853851932243760072850200675962727427150336746237659595543530523680973338153250759171672052322692524783859,233962301564917944548451073385712040181,38332820853851932243760072850200675962727427150336746237659595543530345258661580783725240552016267778808260704502,69726994941178295710906040159768424781928069959634206026112438508921055919159819993851089980712138999,568904797281299145559889536538055942349073162236438872786010250355795820508277685557139925878791942507325905382258936,314022468434755028940882516788843937486663083215558625178907406692602049994533586816044217026795389079402892610353401,38332820853851932243760072850200675950966630492557643658592896511859864072088431806980025338691996094430233868542,42090562382727727665977216912732766292773277007698390623560322288044668601835209793419877712916431936132716017920,2834736740212268011643445911160719846619606442797197403722380832588645390232856404263462368296006681864253470518913644806,69726994941178294982382959924379902452061655932259733317603189716579256203046322352259007539117668615,571203542558132592495680955736934532667407025484338559347682431019574177934196492265797695324121974552840,28559851261624356414425208422185227,1916619174420065304151186032459043423762701,4679299420636222197724619482259401687256299711710778184641891130627985102191024476981674436450834876924541200,53062953329447076506676870260932548884672465876198061059504785707043149167170660441282279433370071316698184661267,69726994941178294982382927355867061034526396711148924912036630316788517799851227328686682105920469270,45615444410427708671026841114315904901016286310383395763513553063378133061401510696370149063310546863946429374876672235518234,251163716875157047058383991799626519443946363683819843821534274321705450598796506834254109,2572472061417513197083710745863983484195730996936707549586000490649461820711209652166089825578335296561849175138826828063,571203542558132592495681029843871092369589877125634498511467344638729232694154376793348991384045272283424,40891804018022546440055358974867745,1508732997163863097923444534693267451703691783807187234,75909575570188975739154131571968556301473965264745445413532822771552740051154946210659509282993593342304935065895,211377857962374115685953423466412753517278702467653548897691057566877069493436298475714858,571203542558132592495680955736933980487247846117162548380733525108110064747277217526157343995436046858539,571203542558132592495680940899262964170089768623363170588904552810346264521175406595002654084661896132908,94907467507475165426934667592793873896847177599308479455320871874240816434989963082668776226506648013327577164138587905711038532707028154672,38332784137714459878631474492042799209606580337145931274663172716246904206660107470785625721792049147629820557617,69726994941178294982382927355867061034526396711148924912036630316788517799851227328596605715326548275,1287211732179677784901991516364742964950085630963398964,4679299420636222197724620332214085552250477349518928137619460712915887310695661676472857118109218857336027448,10589748564645666874305460774717501057687892320897510564395440326330105044275188640333722060379553589075629084059105849552298027468117449946303674684,571203542558132592495681192880943977648548451952960343431697009264166826074390497126138058099619004528958,571203542558132592495681089142993259598462224753517300622141517761994124569443679885332628774612203845952,40891863459698679828973265371281729,69726994941178294982382968973949955008306818115222116681330752911652253279382390871033399251023542594,38332820853851932544145497359807510009832238799971046173125692414734497426227766972786843482140612052132422596931,25440769581818069915506808753508233179612259662880390642147761713594412885577893195172961257027129607506599416369361815435358477209418055,13986970085937721356489749807858354923059519490612077156131319374594592161288805031671819228925533535559186759656648524997593427911367765429420407120,38332820853851932243760072850200675962727427150336746237659595543530523680973338234380393959501401277582863874387,233962301564917944548577176365174405461,4679299420636222234392760908187022997956215269675350070875552489004050304856229591080149254724095190673504598,315254382392009685630476080883947761554825790634408421674882404876063019341609231057720217828197350238942476342770061,35038538815480614963069070989390947010499499217107332319554797345443879298679314880667113300317880072549790715625630267980175,571203542558132592495680992790402536428407340980268480294883457762467720755192963871292497727062653647300,2091570640063845668830127279001358130053741033768258611948400535963914034934605293380509372431815491958256282568003781262669259009795476077820052768819773207059996680570265695315671534,271527725895776373477705802168812409902087822556684105727138733527762097523922312567761518232383446969848901977496655082096885081038059227056970996830580315870070395669188882577919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1605285790590845722988579586684854971604176088314352409697074928952999756579230158874803209085441088450254114025558314069744651566356472497809674406521242747902500229508014885629918591410244918232708687852709737211868322185116565806591551158621519544102704098782910695010130271001585394626361404886887871211911330738653254074100185128534640958552895426042042744592687920270322369748544598685120479143190969193358475297571815208994630720107235663799792950946512609439930979342532048233963309123811007208231006213302019605533428442343831796681847729849389410430808146056713362312129849484877550990098623435990136610088597995482499475082563046952728585129193367180556593987047951776279039153685031272585866568804729040523182493459396298422807733464679549728914781632473823680074223950841931179197559815054196760288078084874955694499920258951886131884033375560068666622208723770413647962132288878080572936084694345437569076107395819820619835009043847273718293357787919994863371515102032221700280292549241719583730273232852985345983830620591721685602085640931504314435135770954109618918754332058907325717503629703170131226782995811373580201238381688208539766815544307970555665739689305488517455558303809081665563134273764821059699895310762289465312280436456519473323810859432421617813050071354338590232039735900024750875602712509086828760175116100971470647750598120418955868414387685013836643563364883167453400343780783628954017033872230440496980663084335981309948774538164342076975461292357028787598487120856683209523731759070075195362795597120000488644336556994753817098556363771760595207874507337178989983102329857323075584670686904691204086931841705041554918914289285833772342313510167861188867276486093843653016176442115621404605453820424694309602082816252113101063818206904595589103769174648921417807136747422579906026983389411934508421221156009223106365872306043333784343846864782057053054419478018113785584561216200721268955992516724327653128010825796951975519969287195704024407948280726003965160882818560686458688324035037517629040215001023712790012945788660871094947584183354897936849380351755304728507187884348666159018784976264182336210509567167510248028312767283062574273391534725589664534365003502427416772540027986547082106940014502298737857935715476637029010998079472413220931877387405938777183837193611189320893926272291671040644676625628745874700831256335543781930617318354438172785201633227464678182820570750747402415611581327134316000887576800473633796458427237329943936976811918805994463443122967276239152393265421317262272773943006455328875004117749294831122596458884471029841366598785002739885422300081020319208163687881607971110771990300915780095398915613098976355984443082397914139543624152279867604905682031704533043550273782617400400443509791686812476760006030117174191775482128659443027680471294987707211666015774940710278494542274493642972838751708864512043794155081333512255306763058018482040748906252861660906679023307523861900330108005809940005756262963231536497542063297574582876001012663240307468439101184503967092715530320362642253263306102762328634741778961647479032958561869003685352011194352816389)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4679299420636222197724619482148219568584000753193752105593663246768202648120509097493800618672573818209417802,69726994941178294982382927355867061055919161208906637034778387794231721743307544750366534921101621843,8511596062155553586716666710233726150220741942230887417419008281267668704235589338271704798051149,38483200975587119827938974717278705374308203891704746012585130072727879586590088003210368532089183206935816682319,4679299420636222197724618267846762202481375384562591093464306096622356598957712498013335028448401301432286033,571203542558132592495680955736933980487233034165592465578538446720087618226943278227212286322715077491538,3496051482825508956677266291540,148890899172158333981001919717132221271,148890899073123130838171497722517928793,4679299420636222197724620635607881564616213935657745216056513323189500150376528710393862992591683118281374558,38332820853851932243760092745376558197183532915143298367647817034342804173091482463588347817645862855171828202336,4679299420636222197724618267846762202481375384562591093464306096622378379025065702439013377231290772129692514,536890667246728631199545681457201811132635350201240636656421641457932614390514934588468824644153518100834912592575331,7761345398160741017207573635326314857661807460,2384668572456279646185281767464480949685400494671740193238824535033319061265581547339598932480399355094001960528454312519829031074661,4679299420636222197724618753662218132927642502716362750168768147292256653811495137034560370862317192278555494,30659633407611944220994138217833444221704651064473052029724086909991106862356243790695,65538411529141678746777945366585136672011140935599870928193481691767734864849410960163245535247089921838630943592,65538411529141678746777945366585136667487791593884109746419042177678270599516573748674551550086012845754362739561,65538411529141678746777950339999922411699926302280532952368099757153318531270498015966214331019716831893180758890,4199373111202884625542819265387,10000225169259269923215674784754449595871984319464970447030394446310211062812493503757646052217875535503670126,4679299420636222197724618267846762202481375384562591093464306096622378379025065692535493062948248571862956912,536890667246728632293604928443065682495190958021589347062425644306891468845634960781316893055919652171281873022073713,536890667246728631199545681444768548052708828467181798747618126768555285198021587476005972712288027853256139284265842,536890667246728632020198587845190709658709278233546471488502823193194376583449346334585441296044016854469648903682931,65538411529141678746777945366585166310262415490947040882550006489595088171818169717171836198857753670740388985716,536890667246728632293705105799804015093326403611089684458745491898969556448072205783471278855248718780355595487787894,454392716773027690348836441227631247365788470889705018636016417928218517976635970154029872116587259547720312267324280,5568291554007288656131206190712390734987339637497973115663275520431880054192049647538405797980981842842258192066404268921,5649208498982359268503523068210471436037173015007591881214380512215544752512622243712458411005955821913143843700143668092,157130338400839573352293885065771998076831536692093,1708137167256135421040664433310476936649469209623107369192782623904767044042246830205788089334750327989975731383441757659561508060030,11585384217221089529655110790135970934673727734290585871010846807436606787128325294289950244721812906298905395515299663662866124763151232,1414231471828746280475477428074477234812038824258532295604742272037801608965878756274482045404812879911160150045587761647420207905665,69726994941178294982382927355867061034526396711148924912036630316788517799851227328596590321895324546,1886422146629189698255732128631401427084588320544587859580179385205718931198651504815121742723,1131140821727946039127620034992226307116060930049131723619163798068903908645898298917004990379659500829572,38332820853851932243760072850200675950966630492557643658592896511859864072088431806980025338692122217210032798597,334986226650931673685770582950122535814,38332784137711998921144027814060698332613110307654641044126433848531617960468774015728269165702859470337768274823,104176327363853098451827135232413713015793635356825271206275376476748228935210334313326257216518470538,522114914923080701495107927634516054847053731944776722993544853095738475230173599230950697107743706092652447165168525,55467860934207481732035698392044926342439606412510024591181111729859065277883015459851582805397138299009915534225,571203542558132592495680940899262964183589490020495074681144055265568303898546078506156955803897758333842,571203542558132592495680940902881798350443373025623390783356079968100622972480583783770917731689954392979,568904797281299145559889536538055942349069543733650206654903263762514299011157270870119124611165709457825658096958357,36835133924361464053129043805256598,571203542558132594485156389746717697826282800615545414145226912673845772799236799911584372163395471915927,69726994941178294982382972594219590739216309431398695703570791842166757977525636062204505699601464216,69726994941178295710935685653901238363438636381090239867670903890732394938686223869391659918822587289,21073691127132268110509761163747327055344000633305579505096095900331506915082025902233538917298411009348912433752108190251930,4679299420636222230318688955518061680927689891249914708552460266163539047645011096174265354345922520162614172,69446386386877337104478703190680657015983885374950594972102149689888546914152047045406631152932644661966105852829,38332820853851932243760090257606827548883167248951979986006402275679678746002498630091768807762523553253468257182,4679299420636222242540904813539799588390397853249607648907575358899891736248472135853373557639907876425284511,4679299420636222242540904813539799585960740494720199893686850306579932364237513139172288448304732788752497570,159522126356168587950231886293395585955,571203542558132592495681289238959362870924905739000736497466294493541184848592119028815633150096646978468,4277165383049877106647924143181968950309397807410581907438307661657697074418627813879072336786015809612879370260150598565,529502791084904666347243361426985720524393828725054488381348511104677535473464788160233113728794671940554202644855718,38332820853851932243760090257606827553406627180368969819705279513865029965860359101146884054351918116346978745255,94907467507476519434883266163930339802698832227409824718133297273419043410353626422602584289072888789350187718586031234310424760823238998952,4679299420636222197724618389396963168151534335644535655898462957098849356853150702387225367737711800812157865,523346227616718028970324761420289977676264170353118160602160606213796045491535783259424300518290451477276691418692522,4679299420636222197724621060863165676997693043317596835314092025793782473276069441198615079145710601858300843,529502791084904666347243361423504457869524417604269646111544018575653962043603250466394665573635997199091407194799020,7798466497908801272069286724968007526763643050478979111214162850040042163365450477320670026523917468089564077,314022468434755028940882659390315131317507089861717415307911287597132440085767323132480835026366450411216754060671918,4679299420636222230318688955466186824949372235700154907268568083445274094514804123484588356710377438083922863,10589748564645666874305460774717501057687653774643453329103826151666701919811950692137874570007347171478898122520552654003065088579942856633213893552,13986970085937721356489749807858354923059519490608522840255415253915866996351670578269567658008169634083838898013771566796991399643927042519818419121,94529743551565742163516254050983896693275554400983844385829543948480011247439501639293334311260676187114649196205897363153230957101219962057790016568242,529502791084904666347243361428477690233623188651520635125788973624978903925856831312554505659474150431591802771454899,571203542558132592495681089136659775263641355489605614153205335411568430726964475531062245018130180062133,563979546506749835658287935450661221992177446059124373396566148541651337342316990907697736545025520736548190895061942,1916619174420085142627575365424933051055031,568904797281299145559889536538055942430596220813692473560864703691834389882660376792282084864009431223147119576726456,4679299420636222197724619482148215045124015408081856066248771941884804735343600039383015110002237574087818170,102680481453307633875054341325883136489733688474559,568904797281299145559889536538055942274941800230733011330555262212182410729950332018367492313007841780803380550155200,2572472061417513197083709677731939119085284941732220709735742059544292368468283637131308809873287827275179829209788955593,6369132329543478982987704264733550044161850159509303851396685976790123718035643759038624732278568709751438002742202109717706099853558316551794441174,2824649826625991024965102476923610537154725049553347418592666937761897652982501840040555566508298536859342878657048853467,1414231471828726090639736349130508268098953122700666072096360377274394693192339934837984289833878486234261716767819777829955306634209,103122393900343185797569853484195323163810223600516326203065171560660464868226983593574126408415995703065219065460606296464113887413751159042714846215139,25453479448251197050673704461738608643930735019174380289877571285002556514721343128129713669694166156456850936210521164200939,69726994941178294982382927357302664749135635661222406591894425746684523063126034509223050410534747123,12588182848790663399937717396313008363025289845992566727212558916063675668060073188310012576313558414741355226356068496044733165702477489526343318519,334986145461851585454457185286364085241,6770979117945249234867638963887497584758046133795491309278158754215382753077086226928605077284718985756130298,1536643414159016528312709643104615278689610576903389488991877650220296754332751731768917831439834921847967106511973168124223766243237913019137021,1292693916582723007117365786961818246740293449907081647990960664492177881526443698794693234037816406430329225716428561041921661059774476328221695]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 774022174062474194123052372175462135317437600469373991949400978746384944706783612926551975121830046258895591810109231671928221052086772626032823179707575535543570305427669220066677716000518916826589169447003833370516911773683226348039063469143173718516456853914851328203120831591545333435814510054639834698437087855067901777610252594926813911916209503997680543579336618570332028866928801697238194546762233091541954549223660533330364416639363382009005322284177461117804770322405050096996803442428443134893075844317235249177877994758502750954457160555127959082209982656707376966731644161109265017339286406422880873173192296451844337027578341220983052022458395795949310335593371268496733094199997436349244216299880835809862002941662603798497879407543198676331079900415111827992458644626869633379043453712930689362711863247064059796933154471487357578158053555957392958460206087540867095470576436252112385466090175422246949467741620847498919015851129938747858201917105761555258732428927825776900336977991169438285940124514655578482068788291782032163740729427207885541195240344281295728862882818503864214819839029327143807000655061666725853377578469361067984669176988021714272477264730893647937260199053926293324797981726792465349634541085203299691827947618313499282962293130802145414857250612579111399676491794425572942751341675233491581799320628732638060164906136940100866251995362948851492729350252988147688106590841780127400256078781585580152431352401704635934803103169936562263737908761025555640163983484628808350286537279169066381397614703938554158509055577709945639390885931866922526388863730490400490818678800691954533907683749731311946309050734553942862525018087599914880704580778627548440551642224150757885484578130737126262344079194711984523703262428607390440891957569519329189279507723986396786877852822517906098100283211921399917840907366425854396109927565767747254096952800425512453446284523925463983664856879665487415892932083468252103305836182683975718238348820089730185364203788824420925610533650524876426459396323354016778295444585620951587505132560655741252128938047151172132781063535832977226691520057048406857440722065819264568883802125638322540371853138062306978035292935527278590695489456454916138882016419296452205153189243043899285400978372087230455699770128315229838313742811284541831494240554811998780137849474514085530162321829489346424934395630018763148607019123155350568239184022473695368462454029186097764164452048606036431217089613296214079478839855819718450697286757200441020222970216013955675690975749547005396479873072437836002049194270535047132479582584737555507661709980813236067899729378170809658328739346679110972638934313217164873396488636180779188190159306221587185344697340942419451553054621321792475969459275956915676270721604447067841274956558393667584664108445597437427856186632553780294862770386573252811190684333803836753954729608381045609170356172347529433401060755142479969614536812824452704970477059674182596537236191795234207542868847828458966049288562230106385846497789390791571061390709079982347498397204574190147343124389249138928069437224005664364398010217770428686191934258973678666377131514380049284406285286904191017108142407261337937394846560384927429822488)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [334986145461851585454457205078378691597,571203542558132592495681007611789958804903393466409640325100559707683764426171803376179766611249362746597,453161404079390362873452721233952540267979845117670105245983036228322539812994223854930455377477086201192467205832120,3712298222218365852659324692271118413286342398543101819745060991257007005010954074638614919318438306821196984462390443450,571203542558132592495681089136659775196236548089354262348414625848719996462105992382650937339389503716796,824295792116373127780121142194638746762729927326600217595924067111932332422022070264765995005267503332798,453161404079390362873452721228979247136177263358649719386929311483069309333062479629284254688402369465007540168408513,30411147036412853064985187879752603926683805098515333359675495406490407532037038086687512306946490761243958760337397323513323,119487082429181561622279527075121688770843273387509532219459485654323695072006585477159074540797672942,11585384217220924245480465964626266744633060746185544156491953934963658820928347160428960822307556445098702054364646728411775986458279414,10614722553048194812160574832501842175798160290258320672012934724655200199242383899118738082065748148136583148648428561114403953940586116640739016191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 890473476435470577881045596895130397320732104169988885794861213325980423767279045349003948600541043240822271594528583420774957383998860818613520807054688881426696044517604808037710863254592324865122144219999955663332285338089661823326227899499930014189777626748378968885125450173545647205418270272202805310049365274061446319294508615130297651794022688589612410523873232192273534128416143606470709476872998227642498624381934048391641385101938494752096609915802189051725636491159323547011625445102689143435752573995754149354241478036830386231241848471295699930826131254232471334940892535896827568168606937862141327542486284531105758735719424221422245732872366953296796682185959065303051642721744222073959429845982429905769378570721195743407629185116930916367734513746645492824180887491180113199522251075277403936576109564305536178737016116262430434004888337232898322980963893653840141017081479292869573936417422714178192634120953895646587593080889005184103373426766421274155126154447102222308152229787957267777862880076343223575379032476597303871863871919982827641376835524596968065332717900306281121752984824347661580592698542505546947168536430275964728067489480311635751273500802710924762016962394061175163732859433886878463364932607614431679717697966796527190291526712874266005250998612134224899332112262768076505042200958772050446117127657469743194190509408288120316753785484927577306898137168135104932304904082962711333304563573558044379413719172328937682604629233141970998881789276542263507066906852245028493564611881035754649044204953193290369223060551036434268012370744515455319930827392699082539886086605517588437859542406845494409565702758565965878787802603655105451792684658089346527429796544919265422161911729515197543096618196592571679143081053129399757156378440443827268281407497034764006521749273366425940806610048967530536785239505494379726921141946351591815716623003023499790873629995794271939045975501192825336638985818667537581316444134082852206706015503521777422373677943923081279277258166158569503298632197965626786340475058917865058823905836837394545257626063655118151521955274061431284268944001153679333831868789033893451981895824054328472973242980337686680617921575490210986826877846150260868939884138907945370680392506284494412615732418370288075475544349742058567327704740087168142357428465337492418330990029575985195136026230451682830629485286626696288732902045931757045668623703374302466423805593950300570910052819615638687193775706261385252573729827389663891430413125699005459051299434882362310433500984819496258925909379029724582087485091098036789392459376930425151517624224406673178633924977138035271707969739643792537911859070642657083870132418027807116092422206009752155717531299062040580585341158295558831883941152591185388)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [5497891250748574457726141999533443860335018422946353988030508048092711356337798530578707769947995788665710756144816963153,93181836201868181917803037071836012449931525734060,11585384217220924134520714910626119705661029502233304976579310478016119225558163136349253583435966862699779046598880088327303767737351882,571203542558132592495681007611789958804903393466409640325100559707683764426171803376179658505064949071769,571203542558132592495681007611789958804903393466409640325100559707683764426171803376179658505064412200948,10589989404157248255348783896051357137188227188034435392680990407448947521207064621500890997112842648806576245979455811340458427858932700605422092287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 364802553199851372663544262024024798040305805482344562151272058844345136676683458793019042466494626710825519191225904694124780912864734474812582711927788287399064207145085637445643281564986671048950851646081416197561518322713250623739916161230689943367466127716760747847827695285065326724456914298624632406014006459535066296894080262544893031235538026053732252502293098886765618445906967134625974587463195058789273029680354043429618645758595542058493436659768881263471092107834411277598724646001311097665341541305247955028864395034422263262339197263385441001724894520218123710832849689153780968210679204217266947649971936987121098889592771696331669780083051427713507797772115188122976674144777666826282192534522569899821067720927366419175563473540958307874421431129604329627040071497983671245611725935178356752786406667820974281617656081435220749049917593757043787548975086884576400075036203357006061791127979617809930237643576891287958351999251620966818668315938413861458795772928236988641233307854250867811967198949922654328018443820739517723212317629691489229660798340778867270083767848697267186645512896547459324974704859855806683891798747921337935779522999970432809340451899074779911914414129138567691250708660394458565069692152547253030994742991308185236184501205136582761292289550495163049229493019542401963438621988769350236572086668452090652257433277010376264528518227520045002749730350179616960963582281603566575730950576769510203497446755080005847746811015896350413897178625293907812570983911301865041948676545347971004029528593114998172497886174307620323437920386077813390287190822617000723981878737077929032998771731595755236785524442071357621716200703821710728840825383925717715894808446071860615583344018244303657226647177012243796544735908070133619364696094090848408164030009661418260646440719084649064654909354869401730731784340074272742893381292036573111045132614331549901992556251253149506730944235334281686107924221898797167732554194217235282010250262081185351042412148610144695103810112845136321571125238383380432354363010776624401550218086894530354502919282185549224732219392367940111076895500342575040020878324312259987343544966528630273494687847200051616348502910084447127650952126212806587113166156684146675988318673526919851465394083806155065634860287633020884953190929206684579809762333254135726084616128919550841003656353852453198465034841543512200609375050908558502127257468855695366078278659560710266952073610809914840707532551280022346470912698670673162260435119689491424863280425192326515597035727778898525268791112108839069971909501875891751406123111200851438739033676468445031502791037746758711813803471058062697246748413429724593264216370742606331309171467269872857627033761295527154774207069)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [8511596062155553586716666931089609247519126437103891973571487660820540255698141325775756970803411,8511596062155553586716665936995490848941210536028921498051346474217348340056855412313677208076504,1414231471828726090639735706863540003566346702507318510631391813442640830413914971547996244711800858034937645467611648091178850697437,6770979117945249234867638963872672577838962115904926143158316362598876931666756267452013421983083737236226283,1219691643706588112380994861253014789603564,571203542558132592495681007611789958804880355197354561406935662981026422571183044915400413865616125051124,4679299420636222197724618267846762202481375384562591093464307923588720582910338072946343934753301789147251188,1039013191181097849940999259887144879021143864261342956305096005153484906268052306627324396021,34482622024944751614695956630094328,571203542558132592495681015023390283433705747566697318545490979795204108165742810544701752737461153415674,3437802977303175876406784957003675423950761628610359211164620425282045,2384668572456279646185281767464480949451776912617890652976869035921024298730910740206840035767441679238446678021196752361067552817662,47489730980208213719517284808950932701197258925679834881134322051626484223]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 17003028015662214117207072481056640416644156286525107967311748605846758589265200718916168033441615149801849467983047626078344177485937732338614486270627604727637137176258177321418520989644193957578910900160476381829607162439329583814126347672702829348392339271310195866689192869829222515638816519894257335502212717332886796020765394455534835831430263399088133792947733253128430977561379784577882070502901763353618210307002957767904311886678073531303000822656083715328865246233738659472074773150380846982635412745994994087481210281507221445676109757693790890619695912200824295666980192285670493533159171779053936043465645153966390640708325792124924334952400428788794794848293527109014638648925313224668459529549642833514142644511641363683984285420280377862359754501243888085216210256619530968066567964180994446997286874421719852808687629717820835027851325885345339255540650677201351313295949825442423428557920301007640720829607393129130501008281807088033756401904119521592110930532448755841320591467348491258898242691221290139835225989156199564431876379064964653799932588716737493315342056850599963700649735019794524860535437396005515833437056596002133337976592537067921916194752376980605164180803396939326112838794463325927228140448084695785168546924082154998151588096890537745435943278447463687720207328030462869343649082689360591607395820864593035326263505283288556835137405460928680377443804977293460735410524202325500402411720456056462626204054077637787568048079012392508863323929608590691197222926621842283902770473977256055007588905339149131698360870751508801754357017673528633170430660384261842178223663874900549117715173643568649069311622477296691781824229218398599768772502037356607053482660263998870578073413154553656366228513544579418444494337707518116886395180438274185773261908643882042008955123782268988685045598490934888954069323450875565327535460509872221456979849456164272730991956860793024684221567297799608172640701304337649272141666482987610954361221537306255332677346810133449400284092941000974722868965556626171054339816799683258925479789690792588153111500455580115069541676639770716982625843552833160645540453906177926105387608082069307591583222793990738746096644213712995514702005674136352701360186409530985299873994445040761834615553724205583862901407869998308304601744944934800832416980669144822258822170585127064917812147209095778057463464921359508969782379960030030018401228669072793394263177383872817861023664437837413097137205621541574886728154603287972964010188724284068898692695451600489145004528988814704961563396794729183649252828360552447163121597437631785546136127512763041809097504779889937620363293201355102841232993558781651014510024963994027223082198680909975619310141658616039780285733910671502568074809113707397547199560562078851053521468144815667539905484280446322945593455808376472532)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [172635677713467541112884647346023444480129063125485629062137260739971450243398077449024526909796202167307727565338259407415394828,169496773040392073464889072057234768398,453161404079390362873452721234449924153503345621564395539339114385659098221010645115902188406799201600895876321100355,571203542558132592495681089138469910256746463571742861108052053496661287357954985900171551698527935644234,281815159004983350592168311875842785980,824295792116373127780121142193734341921469529514813967130836751433235762621710159506450650727708304196603,6920352984309289372108650390912438140447982900438003394868676109068492416644060696764331247898728204310554595217429370347541260165749474004751326202279007208447]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2589951752193922732901473203323789445405763137950055414226188062400544780738630204717553888815623640435226204418469365100411459797645374485799287457012463821561800188399447784010495063900958123932680324934680219379625505348791582541486355094852587173268613009890446912802546943934999367941025770165167786796560670195488905272394724171348975543640298686874002930751073285252135024737885814830978206659868499245336709662434863197962613230633912484970175447163764022088984128102635512389783221505772015130033911415910087999474452845555189055096533875934106285375223999099078063656667575744336136932408337588014598140138562694776625727666541892481639002993945832445252756420286253685262927406843232372170567725375435757997950645781001827427026254430702252340668753382462733221911149342163790886716537647604884275898517711471572811355900917072023859161695631089100600658916063956401704347408826528872494512050392452461275630873729145649826945674448931089256631870761797262328671014994149122922004202416751682852024803993704551244092828782881253794148521974246201938450241084298255583220356907942867365205827521655348924260286001643755779129841358520564962341251472302806690575923113196178134714030178456157429939421259208953644149772275886850137442865944909417213971690179961588865906963761292116113373572590117296074276462899360147255027417439279302311012521636392775666649599788084550108610320621419041573317855493323607246942141043339313576072344380039273040353291357832009831741522458956015760302869487399051649790774817792879017902679081347380517796536176411949114796111891159045467044891158431556734735166960124643526141518092817400015680010135459604483892272107110294364001329596298874777964011990463462813475610338837238482699097256055132266309919758832102191605432962517367314194932943624696145392574612248324716607725768707601754120536881918790670855342091732544721740153091478454089793223937607449310159690165594121459415207400163597142146402206905001725623860522326368061792190887233011411665973736228680185845349265816881152822294874427367831279750302360934382266587807431715308642463650224640077911555107750669367528023892666722557926149753773714310028009395367743503639498754107494473691127416837443622432841083439412013859870088485992683374755874239961673375402402369715809075520119051147730124426457595914237779517224750760537235745314530310760799510115771078794093567690580061463346997510106044374997717539788714842589427775932542576591500465569518229985047137636652390232115412268207533532398689770921605256894448614077941852399361555206089802759385632697821927175891361253533419787532446415223826742803206714071442446069270593617222809763907510139136330281609827030911185890507722172833193265327719316640628652221941414343080451612359560533)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [126832664939098858635375886216692490114885725617839716345836914691587512791990783906530803]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 500 s26 17408 (Replay.Compact.unpack 500 17408 3930620010990442038471943928738730849732946273039698282698191974920272764803821983327706316001665369337996858783476830528543471772550634135486627942330690390929390673218671918747315624634612522730424685386122655756304216995440919266369197999039620227590272872689640196028758186642730513526199481272280496064649831041914225673855540695326185274128110855989846280146271267586375031046830239702134290994832013417127903637975579908878272886449560364180672666467425725349017290492995563524350805918916361910656936729415107896707852024816524212964252829874849951087664319292740544576959106089059709704872097894466327480245566796599706314444240086362927941457330090820901813474832341388899347097828733607749369387755087759847146395861054284506162041223456807078026563342455828311214571714982914608504255141140204965061505654147663162122326322280091311830119455927759525763881179850484276503606554782039529030152445311734641609254797135796668678559304337629353803257003114628757617784862127585321885116701357792674402784292187343307097843356282638438513385472545612733575701968414703235111011526316281576850561119903857749841908337243755610119460965622828607529772781357301391595417254503366745400427492307660893746153253216262731495378852442032758168439974039780637744121523552083972086006654350708651893523176590475757453440113640008883805247868846775648157192575000171967196548410526697735521124583335931528516728128416087166177585404580956194500557808486310155623559906021384733136555206180479201875355306285877982614738831699441247433988815668213227411934826234630515423268018316303799649972922119707338191548545955272730143098982395078446490424097551707532626702336522837647876281612269450745845606498157445219747078084917049916250195761460949850607949734087844207281499932350091195284060735577210684547411648637923894319850619296531037660349665782635859294171636094496939752949539497323872036935136936228221994878437309883739872288239572614804338923473758092012410422485853521231892640994727082657205922612581771458830929276193452006523325351853425988935843365551018742216138316663760559774091843395821920483011543911727282070512393150528354550897883089866950095924850108524241412706432330162862396198564125999753032275327844897875269263078043183309012484931510583804536124513127494439011305671642486731120265335717569348998957788211516047208048114347015245288727757822532545179885468710474272053062462276138221191494824317331146757169925124369510038906724204933974210162067009171069395093414273919128404088393247248269598899196540110905899694161839110698269613143134196330020611496530447021929969228186720634217499095695262769823810881691401478291319646375348219056293841702556411441394876556676372610033195433793010869602942279274664)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059984204087528422497963316742804337977919330606774400485425160 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17907
  rw [show get s27 17907 = 62420940194195059984204087528422497963316742804337977919330606774400485425160 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059984204087528422497963316742804337977919330606774400485425160)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059984204087528422497963316742804337977919330606774400485425160 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059984204087528422497963316742804337977919330606774400485425160 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b112 b113 b120 b124 b125 b127
