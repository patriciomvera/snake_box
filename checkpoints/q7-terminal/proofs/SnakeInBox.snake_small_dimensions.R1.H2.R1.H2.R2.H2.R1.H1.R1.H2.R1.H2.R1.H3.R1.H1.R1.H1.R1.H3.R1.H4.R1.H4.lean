import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 20342374440963))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342021)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535))) (.fork (leaf 4210951) (.fork (leaf 4309255) (leaf 4342023))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 48933166587913) (.fork (leaf 14844413698051) (leaf 23641312026627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863536647)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 48933971894293) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4260121))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 85214231748627) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)) (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 723006552590849306451524206596))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227365) (leaf 4309285)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 92915779313703))) (.fork (leaf 92915779379241) (.fork (leaf 92915779313673) (leaf 732911281978543932467369508872))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 52, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 737863646672391242176757252106))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812005) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 35737416622121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 68723839311931)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 110507965620295) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (leaf 48934106603603) (.fork (leaf 46734814781461) (leaf 64327135158293))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 47834326425623) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 69826975096919)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 47, 59, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801482776643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124802288083011) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031205) (leaf 57731273482311))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854876711) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 891386950115555052973120356392) (leaf 4391273))) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 66528440393843))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 926053502972490749277473914934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260215) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119339) (leaf 137997233119323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 69827243728991) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 74225961426947) (leaf 89619124215811)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 92918464454791))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 970605443289509498214958530568)))) (.fork (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 114912723607693) (leaf 130305886625933))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 86, 102, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (leaf 119307280490633) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421711769627) (leaf 102815008776219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910169))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4555175) (leaf 128104447402121))) (.fork (leaf 128104447402025) (.fork (leaf 92919806631977) (leaf 128104447385641))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407723) (leaf 130303739076749)) (.fork (leaf 95118829920301) (.fork (leaf 130304812884109) (leaf 1059748007188411278802929418284)))) (.fork (.fork (leaf 1059748007188411278803332268076) (.fork (leaf 1059733499635840533035654152236) (leaf 1059748007188411278803332268172))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 134702322458773) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 105015642742935) (leaf 135802505322647))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 106115288719541))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 138001394393243) (leaf 105015911211163))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691421761) (leaf 106115691388993)) (.fork (leaf 106115691323457) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (.fork (leaf 141300197630017) (leaf 141300197498945)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 112713432342661) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473287) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 128107668906121) (leaf 128107668906057)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 123709622460617)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4506059) (leaf 130306960629957))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 123709890896077) (leaf 4440525))) (.fork (leaf 4506061) (.fork (leaf 131405666967695) (leaf 131405532684431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 123709890961621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123710025179351) (leaf 136905775325399))) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 123709622509769))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 123709622394969))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 1168690358751333830316596068440) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4538841) (leaf 4587993))) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 123709890928797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538845) (leaf 4587997)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4587999)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 141302345490653) (leaf 123709890961569))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 125909316427875))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 136905372803303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4588009) (.fork (leaf 131407546245347) (leaf 138004616012003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900334251) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 129207851638955)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 4555247) (.fork (leaf 4588015) (leaf 132507192107241))) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (leaf 139104664576181) (.fork (leaf 139104933028021) (leaf 136905641205941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 135805995245751))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310192311) (leaf 1242968575382764907675556429942)) (.fork (leaf 4522487) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204713140467) (leaf 140204713140459)) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 139105067180221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104664527069)) (.fork (leaf 139104664395965) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 141304358985967))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 110, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 110, 94] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1253401) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 11 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1450033)))) (.fork (.fork (leaf 1466419) (.fork (leaf 1482805) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 24 (by decide)),⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 41 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119097569321) (leaf 110512260587561)) (.fork (leaf 138000051691561) (.fork (leaf 95119231787051) (leaf 138000185909291)))) (.fork (.fork (leaf 110512529023021) (.fork (leaf 111612040667181) (leaf 138000320127021))) (.fork (leaf 138002199175241) (.fork (leaf 9664815120) (leaf 10200743947))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 19 21 (by decide)),(uniqueC h sub rfl (by decide) 19 35 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 20 21 (by decide)),(uniqueC h sub rfl (by decide) 20 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 21 35 (by decide)),⟨(uniqueC h sub rfl (by decide) 21 36 (by decide)),(uniqueC h sub rfl (by decide) 21 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201686040) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214951990)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362435670))))) :=
  ⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033524320) (leaf 16912572540)) (.fork (leaf 17046790270) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664225296))))) :=
  ⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 123154966773776)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11275493416))))) :=
  ⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩,⟨(jointC h 8 0 11 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12215017526) (.fork (leaf 548883) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362501206))) (.fork (leaf 15033589856) (.fork (leaf 16644202616) (leaf 16912638076))))) :=
  ⟨⟨⟨(jointC h 8 0 22 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 0 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨(jointC h 8 1 47 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046855806) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))))) :=
  ⟨⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 1335363))))) :=
  ⟨⟨⟨(jointC h 11 0 47 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362632278) (leaf 15033720928)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 17046986878))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274838056))))) :=
  ⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (.fork (leaf 100067235512366) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 19 0 62 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162400469046) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) :=
  ⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 62 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 112163608428616))))) :=
  ⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596))) (.fork (leaf 138552156323916) (.fork (leaf 139651667968076) (leaf 123159664394326))))) :=
  ⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 37 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))) :=
  ⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 47 0 62 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482187) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043))))) :=
  ⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596427) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4136971))) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 4186251))))) :=
  ⟨⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576)))) (.fork (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864))) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 32280543248))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2301971) (leaf 2433043)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2482195) (leaf 3088403))) (.fork (leaf 3088531) (.fork (leaf 3121171) (leaf 3137683))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3940499)) (.fork (leaf 4071443) (.fork (leaf 4071571) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 0 55 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335231000) (leaf 22080061464)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (.fork (leaf 29462036504) (leaf 30133125144))) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 32280608792))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 34293874712) (leaf 2301987)))) (.fork (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2482211) (.fork (leaf 3088419) (leaf 3088547))))) :=
  ⟨⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3580067))) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 4169891) (leaf 4186275)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 25704071208))))) :=
  ⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912030760) (leaf 29327949864)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (.fork (leaf 34159788072) (leaf 18859016238))) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019765806) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 25704120366) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 28791128110) (.fork (leaf 29327999022) (leaf 29462216750))))) :=
  ⟨⟨⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 62 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 21 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133305390) (leaf 31609700398)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (.fork (leaf 19932823606) (leaf 20335476790))) (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 25569968182))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 42 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28791193654) (.fork (leaf 30133370934) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 21 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2695235) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3088579))) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3137603))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3596355))) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 0 11 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 26 1 (by decide))⟩⟩,⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 19932971080))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 32 1 62 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 29462429768) (leaf 30133518408))))) :=
  ⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 34294267976)))) (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868))))) :=
  ⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 32281034828))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (.fork (leaf 19933085782) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758))) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20335820896) (.fork (leaf 22080651360) (leaf 25301876832)))) (.fork (.fork (leaf 25570312288) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 28791537760))))) :=
  ⟨⟨⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩,⟨(endpointC h 47 0 22 0 (by decide)),⟨(endpointC h 47 0 35 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328408672) (leaf 29462626400)) (.fork (leaf 30133715040) (.fork (leaf 30939021408) (leaf 33354940512)))) (.fork (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933364344))) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 30133911672))))) :=
  ⟨⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 26 1 (by decide))⟩,⟨(endpointC h 47 0 31 1 (by decide)),⟨(endpointC h 47 0 37 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 59 1 (by decide)),⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33355137144) (leaf 19933397116)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 29328638076))) (.fork (leaf 30133944444) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨(endpointC h 61 0 31 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933413502) (leaf 25302122622)) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550)))) (.fork (.fork (leaf 30133960830) (.fork (leaf 30939267198) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342021)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535))) (.fork (leaf 4210951) (.fork (leaf 4309255) (leaf 4342023)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 48933166587913) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863536647)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 48933971894293) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 688339999733990172990103502854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 85214231748627) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 708149458509379421723259224078)) (.fork (leaf 4325663) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 723006552590849306451524206596))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4309285)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 92915779313703))) (.fork (leaf 92915779379241) (.fork (leaf 92915779313673) (leaf 732911281978543932467369508872)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 737863646672391242176757252106))))) (.fork (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812005) (.fork (leaf 25841409253391) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060085868192602603558) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 35737416622121)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 68723839311931)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 35738356244527))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106107234672701))))) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 110507965620295) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (leaf 48934106603603) (.fork (leaf 46734814781461) (leaf 64327135158293))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 47834326425623) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 69826975096919)))) (.fork (.fork (leaf 4211031) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 68725718605909) (leaf 68725718556701))) (.fork (leaf 69825364418639) (.fork (leaf 4366867) (leaf 124801482776643)))))) (.fork (.fork (.fork (.fork (leaf 124802288083011) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328477483107) (.fork (leaf 64328209031205) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 891386950115555052973120356392) (leaf 4391273))) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 66528440393843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 926053502972490749277473914934))))) (.fork (.fork (.fork (leaf 4260215) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901595))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 69827243728991) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 74225961426947) (leaf 89619124215811)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 92918464454791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 970605443289509498214958530568)))) (.fork (.fork (leaf 4424073) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 114912723607693) (leaf 130305886625933))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 1000319630567095617528907464724))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)) (.fork (leaf 1005271995260933923337441165334) (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (leaf 119307280490633) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010214688548219814063071363096)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (.fork (leaf 87421711769627) (leaf 102815008776219))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4424093)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360903)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4555175) (leaf 128104447402121))) (.fork (leaf 128104447402025) (.fork (leaf 92919806631977) (leaf 128104447385641)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 1049843277800734667185996464264)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 4407723) (leaf 130303739076749)) (.fork (leaf 95118829920301) (.fork (leaf 130304812884109) (leaf 1059748007188411278802929418284)))) (.fork (.fork (leaf 1059748007188411278803332268076) (.fork (leaf 1059733499635840533035654152236) (leaf 1059748007188411278803332268172))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 134702322458773) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 105015642742935) (leaf 135802505322647))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 138001394393243) (leaf 105015911211163)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 102816351084699)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187765) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691421761) (leaf 106115691388993)) (.fork (leaf 106115691323457) (.fork (leaf 106115691192385) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557171265) (leaf 106115557105729)) (.fork (leaf 106115556974657) (.fork (leaf 141300197728321) (leaf 106115288670273))))) (.fork (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (.fork (leaf 141300197630017) (leaf 141300197498945)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 112713432342661) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4587973)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 128107668906121) (leaf 128107668906057)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 123709622460617)) (.fork (leaf 132506789224649) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 4506059) (leaf 130306960629957)))))) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 123709890896077) (leaf 4440525))) (.fork (leaf 4506061) (.fork (leaf 131405666967695) (leaf 131405532684431))))) (.fork (.fork (.fork (leaf 131406606491791) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 123709890961621))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 123710025179351) (leaf 136905775325399))) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 123709622394969))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 1168690358493065901385463300184) (.fork (leaf 1168690358751333830316596068440) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4538841) (leaf 4587993))) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))))) (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4587997)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 1183547452574598831010953281630))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4587999)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 141302345490653) (leaf 123709890961569))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 125909316427875))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4588009) (.fork (leaf 131407546245347) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 130307900334251) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 129207851638955)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873101) (leaf 132507057873069))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 4555247) (.fork (leaf 4588015) (leaf 132507192107241))) (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (leaf 139104664576181) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 1242968575382764907675556429942)) (.fork (leaf 4522487) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 140204713140459)) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104664527069)) (.fork (leaf 139104664395965) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 141304358985967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204310388959)))) (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1253401) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1450033)))) (.fork (.fork (leaf 1466419) (.fork (leaf 1482805) (leaf 1515577))) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1597507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))) (.fork (.fork (leaf 1744981) (leaf 1761367)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 95119097569321) (leaf 110512260587561)) (.fork (leaf 138000051691561) (.fork (leaf 95119231787051) (leaf 138000185909291)))) (.fork (.fork (leaf 110512529023021) (.fork (leaf 111612040667181) (leaf 138000320127021))) (.fork (leaf 138002199175241) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214951990)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362435670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 16912572540)) (.fork (leaf 17046790270) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 123154966773776)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12215017526) (.fork (leaf 548883) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362501206))) (.fork (leaf 15033589856) (.fork (leaf 16644202616) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 17046855806) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362632278) (leaf 15033720928)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 17046986878))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 117659019165736) (leaf 123156577386536)))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16912449603) (leaf 16913031292))) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 123158993305676) (leaf 136353133035596))) (.fork (leaf 138552156323916) (.fork (leaf 139651667968076) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3514507) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3596427) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4136971))) (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 4186251)))))) (.fork (.fork (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576)))) (.fork (.fork (leaf 26911834128) (.fork (leaf 27448705040) (leaf 28522446864))) (.fork (leaf 29461970960) (.fork (leaf 30133059600) (leaf 32280543248))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (.fork (leaf 2301971) (leaf 2433043)))) (.fork (.fork (leaf 2433171) (.fork (leaf 2482195) (leaf 3088403))) (.fork (leaf 3088531) (.fork (leaf 3121171) (leaf 3137683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285011) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (leaf 3940499)) (.fork (leaf 4071443) (.fork (leaf 4071571) (leaf 19932577816))))) (.fork (.fork (.fork (leaf 20335231000) (leaf 22080061464)) (.fork (leaf 25301286936) (.fork (leaf 25569722392) (leaf 26911899672)))) (.fork (.fork (leaf 28522512408) (.fork (leaf 29462036504) (leaf 30133125144))) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 32280608792)))))) (.fork (.fork (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 34293874712) (leaf 2301987)))) (.fork (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2482211) (.fork (leaf 3088419) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3580067))) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123)))) (.fork (.fork (leaf 4169891) (leaf 4186275)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 25704071208))))) (.fork (.fork (.fork (leaf 26912030760) (leaf 29327949864)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (.fork (leaf 34159788072) (leaf 18859016238))) (.fork (leaf 19932758062) (.fork (leaf 21543370798) (leaf 22080241710)))))) (.fork (.fork (.fork (.fork (leaf 23019765806) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 25704120366) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 28791128110) (.fork (leaf 29327999022) (leaf 29462216750))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 31609700398)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 34159837230) (.fork (leaf 19932823606) (leaf 20335476790))) (.fork (leaf 22080307254) (.fork (leaf 25301532726) (leaf 25569968182))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28791193654) (.fork (leaf 30133370934) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 2302019) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2695235) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3088579))) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3137603)))))) (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350595) (.fork (leaf 3350723) (leaf 3481795)))) (.fork (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3596355))) (.fork (leaf 3596483) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186307) (leaf 19932971080)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 29462429768) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 34294267976)))) (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (leaf 21543616588) (.fork (leaf 22080487500) (leaf 22885793868)))))) (.fork (.fork (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 32281034828))))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (.fork (leaf 19933085782) (leaf 25301794902)))) (.fork (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758))) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859425888) (leaf 19933167712)) (.fork (leaf 20335820896) (.fork (leaf 22080651360) (leaf 25301876832)))) (.fork (.fork (leaf 25570312288) (leaf 26912489568)) (.fork (leaf 27449360480) (.fork (leaf 28523102304) (leaf 28791537760))))) (.fork (.fork (.fork (leaf 29328408672) (leaf 29462626400)) (.fork (leaf 30133715040) (.fork (leaf 30939021408) (leaf 33354940512)))) (.fork (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933364344))) (.fork (leaf 25570508920) (.fork (leaf 26912686200) (leaf 30133911672)))))) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 19933397116)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 29328638076))) (.fork (leaf 30133944444) (.fork (leaf 32281428092) (leaf 33355169916))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 25302122622)) (.fork (leaf 26912735358) (.fork (leaf 27449606270) (leaf 28791783550)))) (.fork (.fork (leaf 30133960830) (.fork (leaf 30939267198) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [299846663685100533998850050,281815159173344405303521547842500169731,2795589178279578608743152335584827031729545696354209435655,4040896236944540014442923462669,285803329859308732636102202275495612432,4476666848432160529054062219342,42512821916204311943080085215842405,147385978982,319035490701483669138864181300555681898,32453915510862602248068972507795566,249914985269416724659593102111327424653,1785934792839017557938628384321845416169631,334986145461851586930232759772161773848,186104251976621770942652866670885540123,334985658515652789990457702792176603423,40891804018024022179603245971542307,32886730854116157514563312765433374896712696566056,41657524977320113908159717963498964063937754140972,329669314667782341296265542130132848941,36997412993723310739679069849522479,35569520371000612753713,334986226591506927531424742891830645044,37930847710031327007030,138792112445,281815159094115033863545688605492252991,330331980940255999710076861320063619392,2482854356379633716879521322909747768463681,265863855385792035113829416911774421323,265863855316467392913848121517423464780,45110475893359959425771834543509848,140940972377,484807885930895959371387226,139867361636,265862476152207873676006382408867254629,17886460906318345687188853634374398122149548390,265862476033365630199739766799394673004,43650142401897039155247632450916717,146314006894,43812540278438790198256112732475759,143085310320,2482854357434467581172826530653520412283249,265862476152228425857607645678338052467,145240330613,147384406392,109266309497,4318229862674610502618921439612,36997412991305459100454209546621310,35375028240458303131217322478014854,38944762012251705215302598703190407,265862476152228425414939831104837259656,24016036927774563320228413881651593,337644682622688420911639707092166513036,42918232394773811676058716882440590,40891873363221060651805458520379792,265862476112593790500142607371321479569,265862394982955375893460911582316335506,281811994919366157507995793282596868500,2613538739826554216375616409903186559635861,284473939723086812436538625628543783318,249914984625692740376979467482219418016,45168277109274560818830849553336542011963055129349563683622758180628992436,5513705700409671498727224269407779132718434376534115243256998426841533,319035490404374431752070216153469817286,265863855316467392913848121516618158535,265862475864986437616253342092771201481,494487705428296436656476624,281815159004980933183323050765439996377,138793685466,3008959685169622580420613646585863934530450812116131805045973841998425070221398491,3008959682850487528192314885488915296222391652123854186102399986315170861168464348,3216460016690144799195284310477591593615811476498763526935043760199435472052163038,3453602215448505409545041030335593300910259752733693525649813721372708116825117151,349212134855627321692561336898844120599674943597164353010348197286076834386400,370923151911143469344821044140882855313739938491440006804244907715548345274849,367304649068557444100064149140532145625033816952605234506990888575220683641314,14619815470163130083806073432200015399646157349714990345380186577757216018838470990468124676461027,5144641183383691916099768182370641567259436827509183080179295816187964508975616002460165651125814384533870335969458655716,8511604211294166128119171949110480931152640211032660184234386219276631663043698402141059708096997,119868135844436061810851071769521261568320750190999660572228799624226770377710753395773926,8511596058176360618822962167196565873734333574729463575714674048051763032485617014112505863606759,56431927124199697117418503045213711815891433453995277252630922024972718568,10029417158916787571281164329257021894716413613627085459955,265876511609364159655967186876778418676,334986226591490000208748882253810766325,40242836246227191659959081829175799,365495397647264431678356746858762498405115979285098326944897866772769560596984,33103031893493619138203945705640443,145237971452,271180037251692686023308927341597299197,147386044926,122688147967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 319644351721224656124865517569542847011069395401961018719455166300627926078625129297240417202781196335111678392196942930102934456420999402690184257959521456657954199327263752216927155642020682470989266262862533678906025905332577203951221351675714909527431116394549663751851849138550748334608775811246113013464315610599352572348985968751413012670185639646493490218609993928438335974411798908655131018886068779671726110909124160730304682703314575082217601070444598887379297058208464870844042506413665943313156640936897010335452644254845275558929609745048817620760011595722232963571309725970088403240800821346147400565142919728498221925424616143306331443364197583060762777678836753685426332636964828423358316522120478120359650461826072779276053416090522257369167864509781889473411035684690223989131461821480105295601586401226903279560176090057082192105532894457765327673734022816130945684671902687485283632166574329296168396698031271500718229538649034127595556963442214664456417640340083077501283108671555053722620994145205314102146059737630472643204524292785405421857149358986687538616476015486283960474993121329118051245015334998500566170460023791901191934806309908855250723859018104471731923887698118778484424292005990119616762205465248696822323549276969675125126869766574234657877620274234053992661017915812831585851139505175103929751162691685890796803322641960431665266341102669645967275854420261973889855179545461194377759098702322414267925391093179955135431544694075934999425365309223429177912008810883107980571033764109899173480056504116286513684570535569700472978411156469894564948021673371586593410828981177757586953380485498901676075456601399963236317222825886535752386780144065739923594718113861478733188774369404426589797399229977541883111137494352904384646570607641555015698558601994272556945371861043539228923622956104907855957539734455811354796350437586786640162093690065424759847167219075359895519791313414842476990610753972555039208947551461653695046698795898895038509393177707257721812326134702662353152363027445801714475195077801543922388535655647021363509067041844507993653336074745520892270012612656210655272922776895753811579901008098086439563729498266811215057215021105908996106587876891171496981165590091043326570450874356007015889157587261358875928938131699979824989883422993977017902134095680379531501176586460970449728845904524196778891064143508901465439647278826833652425255734626013348831284625031953397495817655054841509761348211215609422696762920795160007292185309699207995543277818928067782038189186416207964446931808685402345875060232622355179260082617590486550930768986718029947964498969794718909606585426684884859772235614583399923369850076101424717528639910170377419998596971931504218951357709880670776990595377225801312963446282968845372312336424258480331697970904867898965251359147937935834808839387551836352064012647371053985841220859311302338538463409484588608965028697755542169042354241789162895281043300308411367414510699521265478694893425941894688934363529661805696086799216575995742312188415651016191426604421199977549896002985600385273772481816325301645477786240667822569723411381743234707113180449356240506068755934492572287772563898668809776778577496923689772680716101129756366721187615159103485982976835898833521358071302589066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [146312434176,56226991077920275010064,4991675297235271593199790232081,56226414581983599497756,133425566238,30912303818500688910586557763949092,2308629782568754278569007318326520428368421,291121621600902208966333579933303640615,338973910638288843731310175021873173037,284473939604236106184404827827779015216,284473939604236106184404764054225556018,40242836246231619455138262181909043,265862475865004573717246924568182395444,196739374185465904240951760203689398838,196739374185465904240987789000708428344,146311647805,33103031866897103370584529874162239,148457951808,329669314529127012709926804134576001603,265862475865002155865607695309296112196,40729594278142440278533253914792520,40242836246230734011422724123497033,303082807254493345407579024947864146506,281815159004983351034890149853662548555,281815159004980933183250920594776265292,489429117916439902088291826557802134015744065653213473526878865420659139809870,303082807254484882484119864774075093583,148459786832,319035490681676628510171989515533554257,500284626282438295409251606402366625376988126715617276405578013921400995713619,26612502229794678671862617197515349,2613536743550582246417854452628574393373272,147387617881,149533528666,150605697627,148461097564,265862476112593792714022118791179670109,149534315102,303081509170366727872543827391292904032,265863855316467392914352535669999932001,41297521487585983065686653573010020,38944762012252738341072510657761894,24016036887874255726649669692133991,150606221932,45516262685145530513867681840501358,2891948832027248034652402881135,289791500574969112473224818263677047408,149531955826,2177945403989849778118741404711951270417011,32453905637567794908869738300445300,265862475864986437616289366491743654518,147384472183,38944762012251852807179409755640442,150605435515,265862476112593790500142602972738097788,265862476152207871757418897952702206590,33103031891077095934748576775836289,30505982130226771147785024806064771,42837340469862738669863241236419208,43486615319706200879726026239840909,495761498120124992535858512353374505968046640709083739909285115474079688168083,499380000908791123642845105634896003088461327729885007535518164974326973469334,45434994447018386152554990564086425,138791064218,138790277787,138792374941,41944676733798531495709248820712094,41944914447302065171209562179834527,41945152189828673927506035142103712,139866051233,42269195287456958222492404841288354,42269433000960491897992718200410787,145236660900,145238495909,145239282342,145237447335,145239020200,145236923049,145237578410,145237840555,145238889132,145239806637,489429118239959263098631974110711886007320938422681521563377278848646938890926,43893531317140859200334999466349231,146311385776,146310599345,146312172210,146312958643,493047620705106033195278419839323631136158752674014741153111914920906425111220,493047621028625394205618567392233383127735625443482789189610328348894224192181,44218049870799285927118155486925494,140938351287,140937827000,140939793081,42593713841115384949275560861864634,142012093115,142011962045,142013141694,42918707850803954107855503203832511,143086883522,43242750948432238402841872903017155,144159576772,147384931013,147386569414,147385389767,147384996552,147385914057,147384341194,147386372811,147387093708,496666123493772164302265013120845128256573439694816008779344964421153710412493,44542568424457712653901311507501774,148457886415,148459721424,148458738385,148458869458,148459655891,148461032148,148459852501,148459918039,148460835544,44867086978116139380684467528078041,149531628250,149534053083,149531693788,149534184157,503903129071104426516238199683888122497402813736418544031811063421648281015008,503903129394623787526578347236797874488979686505886592068309476849636080095969,507521631859770557623224792965409619617817500757219811658044112921895566316259,507521632183289918633564940518319371609394373526687859694542526349883365397220,43243404621879115461828206064210661,41945350216704183943947613135672038,42918905877679464124297081197400807,43243424431337890851080237217977064,42838013952770161861408697499456233,42513198258443458378993460449383146,115653220870808533282548192456005915371,135591640916524621905897586804971803372,44866631331544772338139712624661229,45191149885203199064922868645237486,45515688248320401180953658309939951,43812183745658419133560577319637744,44785739406633699313910045381366513,45191387598706732722388990407086834,20771099043283620086169228714021619,20771099043283620086169228712186612,44137058832097216925039268753052405,44461577385755643651822424773628662,44786095939414070378605580794204919,45110614493072497105388736814781176,20771099043283620086169228716380921,20771099043283620086169229522375418,20771118853951321331077884498940667,170156843362579415745898321645895422716,170159358411083247937959207696434467581,170156843362579415745898321648043168510,170161792300235686138410081366589772543,170156843362579415745898352436516950784,170161305522405198498319906632558711553,170157411299761297377598508760310223618,170157735818314955804325291916330930947,170161630040958856925046689788579418884,170156843362579415745898339242377220869,170156843362579415746006443225620615942,6888662979028283339528625547686670446627336833017520629807696912585480,392634279381177139869135896746898178759600533688526027428152688041344574690057,4991675295168948019971099366154,367304649068557443899000689280500968570611671400894995733151103759573372637963,367304648785459903343788438170033605495897418472150169201953123329488630321932,22718210241905592385379408646771469,3453602215448626739178271836236225044714178655147761952905543567421616346207097614,36672854840491327065958419338990351,30506655569610208934435771281085200,4654951975344502349295367426833,4991683760158820860556136420114,4991683760158820886948710454035,4991683760158820886948711502612,4654951976229964090230272889621,4991683760158784831759117456150,4991683760158820886944415486743,4991675297235325671585865274136,4040897443361007893925282976537,4040897443361007893925283369754,4734189810298395324043813131035,4654951976229946064833425904412,4654951976229964090227051664157,4714380351965818014969986159390,4714346501600092891192249684767,3763492480381300689683561190176,40891863459698680045194428683129633,4318229862674610502622679536418,4318162162238362223233834029859,4318229862674610502622680060708,4040897443361007893924746105637,4040858754192879256252285457190,3704068939906147500674023887655,3783299521305050712456902415144,5051104882929962842485103203113,4258801487528998338447463879466,40891804018024022215632043527377707,2990996125904086208419263091500,2990996125904086208418188563245,34888101789465364865018655418028846,4892646137688395506226247963439,22717160450618391376939224295740208,3387146613719590219267166638897,3387146614605033934805225116466,3387146614605051960198850876211,3387117599499919468166973690676,3387146614605051960202072101685,2773092081736095763897082188598,2773092081736095763897082581815,264533085590115235525574396691014423352,2773092081736095763896545317689,2773053392567967126224084669242,3367337155829644687171580990267,3367308141019678125712682390332,3367337155829698736964179202877,2911758290802637286683556647742,2753282622960706511864854680383,3367337155829698736967938872128,3387146614605051960202073674561,3565402728330794740662689600322,198068764460375793728781835811732689731,3307908780684086572791647114052,3307908780684086572792722690885,3307908780684068547398021354310,304412197529351250052039954364388152135,300424026853304951324385557357011276616,4714380351523042100809141457739,283144549279841255679351079270186554188,4833217761362263787724288037709,3723878398533908730527935632206,3723878398533908756916214698831,4674761433972263605541853205328,313717929374217887349262090001648882513,301753417108369113671978021957971153746,3723878398533872701730916668245,5031297842006212819711761978198,2990996125904086208419262305111,34401264537855839076643503055573848,40891873363221060489675871935042393,32453915531416555043027916178330458,40323728142121093119953518992823131,35375028240459041073037864898007900,319035409274727554664651217958094246749,34400878286054996355003299541554014,41216391921714895130815393932153695,40891873363218994166107041290752864,319035409274728764623614601508596749153,33103031893494947303777252793357154,3723878398533854687332407186275,30506001937267399695828636403503972,33103031856013376667035917302731621,24016036887874255690620872673104742,3723878398533908730527130325863,2183405872353313682518170015185293853070184,265863855356081473728528659517924709225,32453885830527166342785339377587051,225985959678008653015776373916385317740,84776373126109209735063856481785886260521790346093,628007806612591323364171776686238802803888787673682694893468908539274905501444143147149626437947488055888164673819502,281815159173344405303521543441232434031,32291636424574613711617968346076017,303082807254484881893175529471421453170,35375028234414411902907121228452726,3724019843887875353464639591287,364891908741540593091378091121184084856,35374939035030409237403622839522170,10691886244383378458579215884379815318271153956802494206843,2177945402285968901788788544664274152723324,22717497184816186673604562641916799,495761498120124993540243853823274593794744713319615293725804841606743616656257,33103031893493618976058963810030467,111667484618768851207540421177471931270,16876708003264511321536722106848137,41216391921714895419078755432960906,986045281653336964568632997940604452620201696724689740444300834667006469930954674050588742539,573440552202098273196143864778485942437511094783512939323119533069020163050456704210954659743666258056078,3836087548218650282393803440915119821295817616,41378651200962255605637966211027857,329669071140206929202052464347744572307,18824324472458768444223765541557142,329669233399483758415451884722773824407,13630809339458528983141885960885146,249905248999732954981413646400721425307,24795162489738342732703,284473939604236106184404816832662737824,5051103672675887547364136162209,281815159430835933474880638422035305379,40891873363221060489675871934518180,37930847710032938406822,55769359474907802993824763924049026706625978949406248468569991010402702248,54885935942518610829033115173677567448712237000968438989509187909756392362,36835133924360283479665662222242731,33103031866895037335248278162510764,291120891374731728843041253739219063725,15659525655501925509137795014300593,4697642927887374343151121125601947974427139354606684016037160187107245845556106723680710757759016793541186486,291121621571191648023484453335724659639,411631307960118083288080071005089945926828294705986219562868301165342505833400,34482394204079429426728637911274425,421582301690506193747347636259304815028586261614717035266789878146938259903418,40891873370475058129221416012977084,34238985495088146722386423364817854,14632251872998227125270435719571044792469828237257309768401751212929537219525278700482,41378651200962698327495735240266691,33103031893493619390405524838421444,38133366589275865827005862751867846,4991683760158568623784039519175,32291804823107943934244923040175051,9809162818860278174673754452350256399897512714510528943052,7224068506856297421,305741587833946313483445275512317285327,119867043093184184286001123814762107607181621617556561597166802906682792428595131447776209,3971621163802630309371117048788,36835133924361464179372770690438101,168832401381554651715684046042964956119,40891873363220617767842298336121817,53119088877740226499449817672934648932884753104092820031387581708463772635,360972269242311608800607912616698738232599549184236520832104021589868310696924,41216391921714747845126165756548061,291120647708517916223070984794799805406,265862232723699100337762592535651816415,19148843016445345784024781799429090,50468818280572650005074871421820271159143527258779391594205172406524842980,270821817014423915722347493,40891873368057206489992157663499238,694490972321476225367011837365143366586048738488751081,303084186705935610504063659309661426666,149091008780065036875210723805539438836380535886827,30506011848043777960030401059361772,264537061606031335744268153004509729775,573443834179757490582812558499468420947648227364349986457511260877186272800995349739483671688795937838068,41216391921714895509150751201825782,56211071241102399076220588299234756335582849923625153208100392560725857272,289791500624495176968405524375828206585,10973295250920563293667903035651091672306750461,167500901706355972364752476481194300414,2836637678503455858569858127822452292686847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 436591938004921084661542221277704006062912849934979849670966709229035042538710508769540261829142296400077171860489457409307987967877910632723337118439038244984535271343165672832552142805338468680563840582545326056922189269659776767809954411371657516023518236995402946295954544244949087913953889314963268266708886759537921949214348721025384075655521980263125833926134751125850002062666197894705168156429305298357713087239350304915870395372108839673764560815647012240573540830047374896807726942658488500535532658039042470023754103282766167365439542520433016628727113549598169486453256904468247712438707678369949461957199835346903480120373036489645961975173642901076025601918701353794478134855735215322596555569993370516004006713918901751982028795670981512179723245848163256560217315374977691314242331056143984032174307277478521633335902420533881365001647666511768104619128831518158249048870508352139376526581583657712034190848876295484068887829386443583820686671687195783674969439407007448417084250409580899033506744454895432747975475418228215247428051105864332350714092722990861292481636349141703648246241120607591076400002434234039851084782980608711141916930477983372910736686881176758466468936530897150966638914398410527288219492858916146363651477353717246271568062697479484291657826611159323188508351792782619245799690615382256387738529300857329994239428206979718341167450488302456113376866120667635832933035319278471137166055850175235410022813263160099440520323108810807791287049477435365277041286772066574376089102811199882107569662129355361292122825672719521410207017414345977870652160156808671853527894194964967137151389229166486384930013622205699097935323145407706256983065557278024455496322109670234764386351312679457733138455460622424210975169473468622119614478399911631544255854933004547531023153213503127890910564156439043159411833665540687504170597755907591648967088737274730781221564451924108318382788150803396254800265513243049321693067404344006383756900606427466042224884289529145569155627778035124375489895930267533993366466436720634919044226694563341510368295501840079269538077547456200393964660997679521774427419739905437881507117089268929015523688056891403871962406943909719401173427483209524774753919554541682650654567325798128314916399297773436609011350458109640620717794749148768346540910713363999057050106768961859512977727163322864707794888055731743104849204874889240332868104925625141733564539154938073197114194137205640273937942833319402164995181151928263800381031385852644849602022317025301076854669641808156213714451872008432495598852951541020907613858462978410928462349062298985777525890085582469274813117784893185887980433995988761311699476083921628582801964675187366945046517977023421217472421250443035461516959666058089119764931151252855489385831513676009148526327008939611119252670745548607670002583890064339487116366544156301991491793416693294467279067879240194531231004353155515781071808434475601015556425940614081263027007401767453049016541453156391757076859081233021730248235533936588003829505219916272435000410082396935523133243220815253621575137756949659859603206565326795451158382589494881377401431517173627883678246206662369300947221434928437710558616924951327997365874675287538482346597366777715909803383464768711967931661835288479524093498230225844198980690088648238909642415163958968404183126450304646739163940252628803721289619140683474751807486793547190011780146349573507653564012859696124443555760885066935979743707837650119838628611094472733246911684220867632304958585225020781626254301490487357976189927858548794418689294035528314051552433823184025964137892046420795609525986212805472609956023765837897470843922084890680549000260935221228012326972272419471211191314319017197807433060427286901702159616597359964983924311755271308658787844691074004025961733694458589567866209141959810144465921276024932060268100371168008004106598851418477060100056616148336835174155721886211452629136558830254002857222816933157634583780818119193695275003247172196976034535565697086558642086018768259199528009838091260247096180061256895191093447556164311037943416931631487439587327736146508718691640902081601098259677919199471365083622423496797127470037984779335893208677908502575955079675955057711287866589915008215274285194687010349499992836649541177950039190463541097801263961344853786752073030133626143524083421914860962959295652579908573844397650602404234620705466)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [346269247864191388985578384743951602688,871577492225659059372849992707,66172378704315485501409232235835626008094229326525216376395043023213045537127145794318790916712174596,488524492461912889315900918430493400499215337992341426236821549781177260839943,14632340801322761491959826222591348066673543050130332700910210380296234706723974681609,22717170368644487329783666496934923,6277679483068643312983147776384533787120020735847868404749,35537307324328882912408855878767630,4460508412449091100293974130459481088507089936,20121873694116767672762243749450770,39674790119581311752153971198858260,1043082286562092229654590856947853418554411049345683569107891689452625102804790350737912108054,32535451273410120687019319627944986,489430664541221469877401759249628074277370438095840461008396731469349941416988,44715231907040337171489,55635704398676391728165,35537218124944732582975341588059175,2052663662457508831772698555000228262548522,69180182227384993208304580516894862296293368286460462503148183489574234320000200336712470225765274670,36601366995458328400945,30505982130226771093697846395573298,791536105812971462888254365995866138572579484099008526836067472436,369546153927249896139770590396387693621,360972268918792247790267765063788986241022676414768472795605608161880511616054,1784645443135147715308358573266603442339618817103880657395042306855128908549618040828628309048,319035247015451934377179498607323124793,272557297283084552955574243353223524140796934953276729738704834696017421256463697578562621,30506011848043777960028201499235390,164838389539899928650383821837029545025,6484263778819862223980580613759011750536361051034287321822822549427266,4318229863412426204780931191877,329669314529122173022097551713954698311,421583295541980131588533026864148982920251414574409027802453821550426487002185,33103358710874244175527688758629451,499381326354170233123524653004316979253209675985180593777165143335790963070029,4090933634744851291992742789229191541903477124308411242179087987256272000003871823,265862476033328148629048984453708780625,2613538739339776394350457057030856751715411,119867893010824533153005440642186826229638427849524130018518318706535149576998546640999509,495761498120124993540194796007034765829142187327867259414243296422734653297751,4040896234435188279295571399769,119867893010824533042469641205515529947342279527885386349479147635713522365959937009914970,24502240263406274219298027116532830,218009618266481635195227166917913646175,8077682947304136413746241519129431675864863960027534678655394609353277419190596093635667127964771,334986226591500880541125431511255585893,3763633925145079588652616389734,319035247015451933934385583244255958119,30992789678530975436446945351537768,338973910638286424698899137072767669353,348278099692785807195385091746758464619,380176407275923842260080016913644009504578146004178031,337644439144637868223458158994343892082,2485967374648880936816183350390,30506011845625926573002721305826423,30992779767755925355850484384502905,319035490404372015228848794768568751226,2613536744848745601196870644443395435566207,30992789678531418158304720286848128,30992779767755925229732102632084611,200729086473202137731848230794066072708,1484698237228753481228531742877358389854549648007533703,319035490404372015081094682800634729608,291379607488858232808019082,30830530399284353119650688324736140,319035490404374432932769940856003105933,249910522426246831590897836140957570190,329669071140206928759258548984677405839,14632377872885266993633043272945558020531730889178236021181363254415754130155737978004,329669071140206931710809658372243592341,281815159173344405303521543444453659798,2765983245878472100632389808238391688303769,2285753309374249991389042569936325691328224174317927989455491057227429463341694830158346196127,337644682622688424011053025839210468513,40891873363220765341790485939492002,1393956766030548562753812837915250739647652,1377623212093557549660720535459587714192549,281815159173355286669023840620934075558,8044263331594158638175548606750966832985212980406279391688100495562635645521855658004574579987623,2613538739664294948008883855871606810219688,265862476152228425857607645679952598186,329669314529129430118718006656287380651,40891873368057206742228921168336044,319035409274728763590578918982352377006,319035490404374433523083748017005663407,38944752108731390824156412240729264,4009403333971475677907286814821973958181911068002885935549707880929852917474137266,76661109205638589277853000083769385107896580526572594591487903875519287810031857175184946153662689447387576407219,329669314647975301553089130066223830197,281815159004974888111430989679873496246,4991682551232749009157282829495,40891804034951787901631410703733945,18912082847258574429138288302037432946685908156,329668097535028354859142040314178966718,1312285674574945972792356012159021376607424,1622633153572501018577571630902482735043777,281815159173344406041517418174297150662,281815159004974887520666802760361186504,184166245466987527707668448957139101836551691113673,499381547210053330421614890773812191358510827403043946980537617595029975995595,8444809796656683161285619073447129101032866680400230555575827712751381745274196682036195407434956,258732558926418998664631501,8077682947304136406305695049344985193631731415682412231204578786405092153100287524960709577807055,291120890849837898482719613321364575441,119213308933199415367355346402681104900236916895094194828151576509321309621903916507968208135371887827,10691958080110429244978243370147581080481912471708927005909,41216362200273177183299364752069846,30506011840789780032221487159350487,41216391921714895509150747980109017,24502408681282565147809607997396186,319035490681676628510171963126449181916,4157617208968249498610996119145085227415382153865611186031640747438509037990712543,8077682947304136413746242292138522237403307451063636313284842813971260889625502754123904767759600,591068576146897255340344000972320756930315641337408676609300395625280791830297445342507044438121464082280009915962669,1860302161371009161951226669517336006492318911311497117295493557849092948662687022,35375028240459041073037861139911995,289792069037106485732038583119149929788,119868135844436061810851071769521261565323941217478894730346818570533870560479126198162771,5546276057922817645541352936810,125340087938321350833278101440190441013300831095473786941049443726103020506904381524284779,1860302162586174857827369524248796782053310794631998241134553602158888122308892013,3387273555357886358414428935534,337644682622688422830533511101596702063,233346445330390054737548657,15300377828439540040699297991635866450028228573886795421637828923186734531787841082791,20446580483575250607983660410607019,6920450180687460792446028685488574289597243622377613785236382129271028652152106770728025497516742269036910011334394387768860205314879290570420132786145434539519]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 201268484340254898196741136547431139304550830983584411756504618286938215417060011318314304087077355104657489266572246643172314885116283423074460218797928185327523308642736108040097787340841575373444884646101352516998530900728221068718490691221801688456688889056014296893466543839199619473755961307511097964443777798638181950154817496175455606174858439588398526822283522660236053005478857341632752576324729384667705056991616123778644953834167869380105297903474973068055218035772414241371100750740741005886796082890401994123430040713593871127576664809972257465668851214741772433514169606491827181351553431017925573485621916832449693562012367472708750146825602211662970323878927085046467331286402163203154816831585587189558856633767859999413837279031905568166859315328874768637091671495624355401060569529139008986092728983514858826586923800678159938777190810979859151029031015039124351583320198943987021194098364113910142944585356303962955091098367392003666658227054572314284059485459009511121279397838663895566388096771524946939590840490552312407074551270712605689603064738724355809952380049922011134254779518197083766370134436017949261429340550309343149045553037759825866366867031805422261265498530019964610639328753847129176408856657352791114503270561357759846292703524884480443531738564460818944717592050505915511596079951904937482245217042382770191549419679643246577934954778698840556323297668912939302412673041235802372337940510531534016530566475231244212970681379673363926021959453626472298696465209051767005659613746464621065070160045041672537266070497644090738159503164145888865430884534905598884878297937714340289807848353930381212634943962175252277836608595181942238806771559668790321760400775486101963743658924704819903238296365992135918549272639879135354701918878096342376850475330606087776772387051619100512543868017121097958138611813446820953374851762945561239863386322878369112233035365311473210878953140196778197225995242473175511148346938361738252039243506397278767494483726367368526511183020690784143321492043550333427151579945663613064285388761234269331581716905805322004014295837616384354133896908312607001395273323248221164084794074896343728619195414040954260587986570607869083913957635984226775907278447969064087736650381604402706260436922977861746351824923861860334703055086165212290132749839888048078487945955306910842602218345280335075343378953584502096530795144640941629396160884408564492477725116326454164328531494422884268685100531368448025023396265728332049063123752468080309367909835502897364034681615148776179920416571991767528610580887617114326801517825076634894185295268702571599160334288094028743984916988087216923400749469169443298964745497885079868269401271363094817223129508331122489185040659947929590319942921832149139795887564951962272129053669428196869517058140024599621402582149319722079182559498255802737914582403473400343690053000690317055806577624356475222369788656791789776736781918866923599990680885152367635725191407054329355674723943457067127298349436037782910460167937209766518832575644515161987759174285835159903450567372300261109704204458199131974560844265864969394025739844613366665406913647615502373967025249896672247951345275588173766774296699791166629662145720097504031045415212723471380272932115923991060783665887654744235137924929655169825182524348496862773376)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [319035409512424132498784145951800956441,102052336142539954041908563716643762164408726757334972428719643,66172378704315485501409232235835626016322154043834666735959976208235513643527296316583572075425830494,124842764746353107392138845197811847701996146863847662546071742933527922153504892310886015,329669233399483758267625693162247820928,291120891097433160043116058959354205826,319032975336058723818460623923826431620,291121134763646972663086341101939529350,265865153628345960063431576791345010311,299839284158740540429899401,1176144145509725456322221967743816121652877,1030860072586053215888464355889828608647569609148337891340347310053350784270702689194279966351,2582546658269143766915494847900507855899086698584345294419869897237390576653000745867161927013462605505234658692696643223,5729385272139644309732461908309102868614849005656195068639080717227674,831028215188680407899973626377242550692165144874214443556434089628,127329380676435741318568128933678055704132762021213855779308181434751522432814067795629725,48481115331049052473713713266196641252332033538756793169128694889639843487,36672854840491327065965033857062560,38944762012252738395109109116442274,3387146614605033941402294884004,2613538738690739287034784303171655326242470,218009618266494932641373158293383517864,8444822019370107238223451542410506738187006769174379002845560764474698325006372122104616534415017,367304649068557445907893992811273517000979202181283684637674211773326092146346,319035490404372015081022607610384225964,4642603440866570072672636911513057172394427772812880256223951781591202952147739810029889591127502717517829805,365495397647264431678356773797526186918467336578876152025076855232738468828846,281815159173344406336665323354186847919,119867771594018768934402708738744618966345136057753789616214676904391004794486585509287600,22717170368644487167647482841929397,291120891097436787706018624986838406839,2853011780385303424781479387309118018885308,1197407569992621785689112292567490223501408153194993342,329669314529127012709908721558024099519,265862475864997320162473371773761492672,138256344880736199091348344404624021186,30506001937267399695828636403013315,319035247015451933934385583242376910532,319035490642062546810263893361898297042,30505982130226771093715440998553299,30505982130226771093715440998061780,4549711394572603867728902718383357571207632599,32453885830529675334184139907143384,981964744073502430794238893830553429197274312766648344652412832418743133546029396279219984090,981965738719990073564417831284226791459530178679496582927706861226637235922066385125369190108,122853471800720295191383571785348601930948400799938276039253962221542099741996974887933664,2744207168237486049064498741149582776047330,305891440483398579438163683,27747505066844585657968791237891812,2773088454958636920009558071014,3367337155829680722565669721832,281815159094116243527199037386030061290,22717170371062338806867940534884075,30506011848043778176200975827375853,126832057780921484445959546800026610396977957240636925639764667082627101083394482501064430,3774540646489700454881276798432494819502846387959027299866612064163567,284473939723092858836524129850534270704,291120890879555712981062928029787559667,343611360027678467343618696126251767541,4654951976229946071430495672055,33103121008251486048833949443692280,329669314667782341886561420658827859705,4040937340422406845862823630587,41216362200273177183299364751841020,216859280307700343175020066524390377872043612040761818423308859777189951919025643267299071,30505982130228837183121280275846912,329669314647975300667699495114605336322,319035490642062547843209503895595259651,41216362200273177273371357299480342,2466209908243979026001605990170,4318229862674610502622675375910,38944762012252443229196128323901269,38944752108731390950257203954587485,265862476152207871757274776168365725534,272036794321000767599155059,265862476152207871757274762973417052020,4318240752009160271838340323189,125838018406981971772366414879142600042555323065854236757332203726899903262926358163068790,291381968617933332705449848,124842764746373010482719678558162513665067155084231187207374535399502846441721258771060620,1022711929166627047491298066383951721990126601758704479273311566180634121331157759294120761305,233348363953903313021835227,38332820835931787055616947634389842777436854657282692560537451606381272502487210503041720190457132452059356960767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 178652041370134724351663887412298787363732039893401412447194301574717857400784938607457916604690549318474172336557723357383767087463925830463838269441922316999393974474099288091118030324314532913017129617330607500300641045081898962993556630270694710920511370469714290960739143671666039510360712773909107753495348251618723296610498187603883572123732822630529257413723238173034940336058653983046184911389450688741161106711490873981516981689559962265912299321570055276595104740721543718928150799424683948889602874206154043808764172236943443438053530104400593272592810400694749128732451160343651212902174531690593629221207358118706663236597395316194600491931868192353310616292530898694427942573177597515149270284011381239059966617215246175139315888314261621820193762203571672871004873726502616468742785395155708978538527740356208936245750237023197491655306620457716948645514499603985105885620850132335744107469932376494611597689386529964507091475532080452302519893931498793750579908286731839439939842456417809489571967990322618508893943201984196673107650559835140663868350756604927896470148154701924651711896788438333364823266902463072563595982700572723986893814406425484388113256891085901420184179769287919074738932001276287594546896358338626416407871842438820910994097774734557489043774797824829465960080584326691743956080376999721214880410341388203622510998832137232936484818563361436806281905592774795744348390758741702641247697025398581974104696466553337466036575870263193656568320498116161476281799624572789329133014707151447652280063660214391413500976675097960440914128080303839392618912861779824797180091051492859576572278237714740971554095734203594418979606127533330221115476095831143267277709717282590713775178523075372849699803239809545831135614819149346035004144853400788620684605361700675969814684974305854129190063860925843503602868731173591671564103028735555883060190699980169131474617140429130098513978474247588506263116619569261659133790194170797241643409041412812607261102696768028096396006494776990750754787429261967949649865222695463551232237871782055025593482143913520081558916903574654810365713655381761731644421131350661272850708249497146985965541401330400155558708061023899056009262442072136212744040099797080643765642044537461091117060463729477865712825744248113758952428559789187435726243050431905982300846961152061041619955605642594134272905282132896033848546931393153423369950344154963558803998686240565735868696407080323162658950084418132735193608702759073316679149708065645597264106119125627462051985851233233778299325279083396106859106420768327775892118384201618733976222190907885478382381755963748191265306364830908755912771462858974753885001619739935689864445904622199403954037521729307810075809231288648393413620587714951360746441882322448148281343424248756237395967527052434000746986622201287707249824982888564685327706233930849536765030441762836807882914261351860108083617650283872148869116498400058249090713721232747446843177774060324207451450943486921936180593356603811781715166530149317199338856533663069439393995019402573880693766602981933642199498028917632987097590617677266952318178351909740)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [124842764746353107392152354790830056570199360514164694178345587170930599966899910215833707,319035490404374432932787937660447496300,4318240752009160271842098419823,4991683760158784831758849022066,5031294213900534324130001361011,30506011840789484884316310222444661,11062487347334487942603347811156493484757686390,40242806535669791108290323269818490,30506011840789780320482652052035708,447816335846779394357946003820304917130975164913998895825198796167815358847101,34401264537855543892709526683785343,289792231365707957145383270091511175296,40891873363220765341737707232860290,40242826342710419710403518674770051,33103031876568657501454156169386116,34725822705595227751661480550209669,33103031893494947573991031412365447,216857459077858629545539413091061171114378452041176425458375856589753561639446631514904713,9318698385400591329472852792251466199440595878303808657557,625566975700484809038979889477387440843360974971580109975047770958209100410538366951039840640272462548246103885093024,5124743169953862541845353952199008275455561346916486790719351072540248940536593201717524103490731645471865054834656286888,2177945402286038239729172541724987471960233,66172378704314490793983434271170771671201638580274766173441435327603011265265287127123134823380031658,840901242532607644152903441472586653722061560068015922736525744301,5458375943586420910,6791441433288087727,699387850602983924527576091772654510293546275623528054488545368240,51462804631589371384680776350106347858118624989023728353414384194490472628,2060145019929749903983484868790,2297891170954439494140212549815,1663917155695621200561049802936,1339513580434639072724848902932259241924793,2337505251030745734092671031482,4991675295168948024369145944251,4258801487971846296999347591356,22554891247294107817265478655645885,23690844888787910139488159622338750,304412197618497440433306697062836148415,283144549685900096117675172342810351808,18824324433768419273541642602256577,5051103673118555361937637218498,4991680133381109779898933352643,3723874771756197643273661880516,3971612704273696372927163046085,3783298311493228867758369249478,4991680133381362016662438189255,38944732301690909958125396318755016,38944613459448024149449728915937481,5031294214638314015085836277962,266529037142586083472810039644892960971,32454083905771664273469045863880908,5278658539781617894542712936653,5120204632899912386988392814798,5278660957928441062175480715471,5239046876671308893378708740304,5229172374118651645804191094993,5348166961139943741889718917330,5516526806482755459275999811795,1393956762541558138892681223561215836952788,5556114288125048972284382124245,5476883707463961467058070395094,5516497788721093635854842370263,5467009204911340248280034842840,33103031893494947573977835125315801,562241828791578349028992383183168493669605813343814233651111839474566035016326832537152632223622387308762,1786163558715603897127738735299199803768289575755558641158711762749177562323753179,250569294733582621066003219586406783196,41378641290187205579067108586395870,40891804032532165248837301326059743,30506011840789780032221489575270624,1786178939561189818558721102654485966793151886603761285689242191037828466433595618,14996761694423864159102792000043106808123880518373821325784995372134693474687047440611,291121134763650600325988900527522126052,291120891097436786820574902846878324965,33103121008252814646752820758976742,40242806535669791162333526314457319,27584988290024277386234661385181416,281815159173355286373893949836869507307,2308603863190734038094812509934100281563372,15543137289603972328926773551474372034195893779638306212056409519003289056625224587501,329669314529127012709908758941419444462,14632340801322761451519906221865388374673332668146620442319368070312052901547963062511,149091008780065037605456717042326952270141921433840,2582558973801097781364623936605067604737929506820419157770310058167606855988821439807339739258030096375514928799763503345,69180182239612680107334673946685748506980072279705523114051030455553778874147721979033411264516200691,9358045557328929355206665049288255018053781802558323174226592596631978679644763085575219068657667704980248820,817864178730110759562733872916783746652303257949145804649645218040,837610233417965232068593503107471952712096088336748763009828526329,752043996437262517876535105614489726452993823323802610115700857082,722424914405480809117745660328457417363304577742398172575425894651,38944692687610538143571344817658108,38944732301691795347797735627561213,4061278192600239190027630182365601882550121870905446590562486657609230521740040446,40242806535670676552005861328296191,34059200197580352201357920282523182644780518766727470796293664259650449856876042000640,8807605889491312172048713624598073716625472885205660597044344283939313530955044945152370553203191767544371458,56245038603079082110803134756218856797307037154313600128620803,24016007217213620471101816301689093,291384330431850247227906310,10750222442123769955399859247435486937210099975,30506001942105611731507565880416520,34239015205649089553432651736652080,2613538737392645261733671389052576612751684,319035490404370806155329021205692815685,2582546658269143766915495248434744236088438168032415357657122533596535563525911473178139411608656707398510165185436064070,1221353543926276454510856900642758286909100185375742342,265862232476071193796244296718256445831,2613538738690739279781081811531290601593224,8378056120747005254070616647370714075168958879509665888592672003069874659361314041507354167581181,19536808641711973402695523045772837134307891711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 82418560034400147061943500203578176369228483489784180975551707049628111896288254290960136960884501763833508412259228200263672997344878608714623455718965681842794565433622201320012000379753189630974147578139780359839067212152728836922347988484704763455857419841503432729697916466523333253277996774537503894639150384312612592197187603159523069787949617957485636420025497552638378645816304877689271009955700290597893890768238978455434566098663922159510744868317275636510267906053214811857379245871979235650905980433353479107504094274226085735021806991970379888700262302720154385182006694443718858706931434606750002468789147884324484728901975532074376638021128818631386808845309098885427953356363323295479848351434793499029009321866878084413397553720767847414741117250415250937653819243215098549346281163603394106610943917766429571164790635115319609548292581220491007017187795534875155835822284531421497814740561879718811909963968276916839735446015727595774024857622289394333267038756881424293146088251614014770653978036199092160506130830020103435832172441376114498926542316576082899540915139198891985027286288063086578686553335821491282419285809500917762513638325601453631811409293079515127434807028164022020570808282563768063127078213201007111129739198383172186334562676402197594987762335834724253596181485478970270400546956081436449515954994576792815257888430799808284093999559526852795157214363545427767610638977045247977109353937197744166303174609835585050417316906962318103424258779630061621120229996060939491133913988769377631478913040792955323929295239459883564229493365354980740571501059957496799096050794597283914892227986179815969992345222183440994084025013832152262291656130130801201236699938254415492325427762282873891011436446685070820525701829549970582502984740851675491531190583833105044245251844485420534393202201484577699097175360203961299323978839306964296125447484761349403779314660149512083481913967328705576017231914625136690144784594514531044143811001420119925179446858291236079087026548430969112279793294543914006768866930819478810605745808533469367358137900334574578050852784884303088410761750472284717040634079762293430212466192037243829757554880617706001548833258580359833593854468767450546142611282340576614855962987308238340251507859401721032993074288953985097581465959954805039616846739503588367972720699322945963557716138084002325906395418621889632945992684857940524682635082745839831524227410086818349848084648400804035132205475307132895483254866488657141041613622186490449577651193720330573285285925075530730332738385584448743223428329532541376218837208502527552963776203403806366754359687280661955942403020465974836264101164632500642094200007143368981383373430887290437075347581850165828788470094348784538733798962366506769695724831983406465101350543415941650719510308568083023228180974603516699884896602739495993892884827835497721510221305840593381313571040254528993814602582378176295395570121629063314753290781533715949295594529869939304401870634953942950364989576238597763731387079473362740284434290922704856076079407391097028527208584003448313801348494756614259672166362833504125188442688636966746804948072517908965500070884474811830738689816391404706989165473124029006896344016178568266285798972993247668351072726597424926973765977299918554021824202562615254064)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [40891873363221060687834253123820040,8378056120747005254070616647370714075168958858552828401631157457528377681036228689739087387663122,4734152332860045432391905286931,33103121025177775851157045530303252,30505982130228837129034101865356054,281815159173355286816489700222483831575,196744648216124740953546574380654664472,41378641290187648300924877615635225,41378651200961074725771479485225755,303082807343625028236126541080311372572,30505982130228837165106881766365981,981959768837620218354491979935918174743157674619416409806884978928974316649317399445350390558,30505982130226771129770626296584991,38944613459446990969652016743193377,265865153390682024259572017104729676580,40891873363220765503867293818198821,32453885800301659398955601280637734,27747594227541633876099684167785255,265862475864997320162473371774298364712,265862476152228424824644020745326304042,319034922496905530538442114549614123820,281816538377208335130078524237524769582,895963794741978550083116122824937513592744327510713856591919093473128698711150475638880615154068557929264,227307561448168514603252426434398559025,319034922496905529357724393042636446515,348268039597815355338288729511734614836,36835223056044292726752563427384117,2384862342304061605556184022110804228381494,38944692687609505252004010407238456,33103121008252814376552237084908345,41216391921714895419089750548454203,41216391921713271979514879836822332,3010983891037698274403704862644946802383677,4090931825493456955636180181290138696934181532644322324145946012554955595687926591,22718210291474945911071304816270145,24016680692862766306410236666452803,433342325015634230940339778247128680640893289600261873356765011594814016723780,566724052840157477584882128123687717713349181300230209651652983862306239374837227876709392640924575079238,38944732301690909904082197569084232,291120890879548459426307418228157782858,4697642927887374355373336983608864492037813485062952982345970549102863349372949419806998556339037030641572683,2700651024622608473612610544094904795536204,186107578301714797240432559398437690191,460780046495515937448811467706386234152558466625567563798007618384,329669314667782341887047811617607129937,319034273459790960130052846059988720466,2177954044864535649456533536978813642349395,348265037206904216298512341443082001237,319035409274728763442752692241749252950,366887697935680064393962976275827006295,2613538737392575932254439693493984985881432,218009618108021682651369884899482966875,27585225980556892053221552448248668,68302910255762133496815505733334160375893068835995614940666720,281815159173355286669041855016759204705,3723877189607836876930057804642,319035247173919140771102373584718273381,291120647708521543885973544220382403430,181245383063859464142528046711726023663068332432233,366887698529894910471126209883959991146,7486552923144029253914982712943588806508740673535977616649868852619261325823801820445122901810274489409739639,356243407532905944832218536410596055929,249910522485671580254054933223639653242,33103031893494947555978831926139771,37930847710032937622397,10055264653818682793133623638817478742996724741480775205598611061723147217549363125598643196851659694859099008,35374939074924961284736969582943106,30992789678530975148183583850994563,496667559690572691332733414673206445852554086924189904029005052195483735825285,435151576383043552333014290353497020741598784375042003741533227148999540611979,329669314667782341296265579513528195980,315254382208460357154596497863662286768597017817434022945840129010527741477586379132226911417399812280231777396071313,1030862062850629762371581806157329639229798028903129020715239121067572310052152219993595452309,4040897444689551778397968145304,562242649477985843614788657369108771841572027329894921666848695558319966233500429110248592550899724327836,329669314529127012709926773347981990814,289792231365707957145473342084058586015,16226957768730665740421124818312098,2504635087292190342452736448408576963517350,24502408643805422017898334552267695,2613538739664493036551565748306027259894704,41468604950067456089009,6699943352157067342337916377577909409603052479982274398548394605288372,96427856828202430009819342711668004930180967361344805863955382,37930847710032400751544,35569087902284641606586,2700651024622568841395251049110788097121214,319035490404372014933574755810274188223,138255371325052250088146331120909687745,59179767377545468844995,1197407569992621795658484658882890735245172730359192517,26612502229795121375705987180403655,1915045585622216253755961214211578569011801542903138579292897677952883758464421251614209743816,163513461821063028370805020468688133066,10691527065739560713736830085046195052333211502576534821837,175401249777137180528676739636844201035943677795279,4061289050648704009607746131733547096173657481352397906467122436542060465928805329,319035247015450725451359883978148420562,41216362200273177273371357299252179,5909976336058877172968082078856312097416811962677091376084,2931641506007522030163795942359,249910522485676416695203154688720542680,625545331532041965391918264843976318349709168916395209273040764158256607933822990526847840253505622812077329792637918,37322139552742917549580387076152287,40323936177705419486350250542242785,16226957768729485148800407407008738,2052716168505033313294209350565311702735848,372869224530734072232611525272301214697,34319877384939780754012693474679787,119852055196291169413986457765953988949612462971889,111694650966096203702588197152141438696898802048342889495337971,1604468656207568808488523078358324660762511776003726326,3683332812225346232703261837261062151255613199498170694491547481127757581560323065,499381547210064854979582868992795105398126009967573876587168909117858276449275,83086567492511345271116615760311262204,16226957768730665866535124361911295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51446519353617630643603554841633933818578865735630437611003435586811551071873988034732655641082502036790918197094804882120981104820580182354437700115864793290564208036468673263025477103491562819504753320641983051483163022062670473079935389033472298960348558828682382702085875100261767041608756729267382131677436672418823234041134249410404945056029711353773097420225123039907603266597143884133383674550782592959870522436364944470928138424897936278208018506041268323603364567826739213476843137825629914949272488696123504992645669397113121377315115464613449645065545535655525086953831787690975636019650092681888934539987912157219682558009180722688260548759782644779579381365156849085954620060612651926752697009878743403948681338091041206931864198752207286418047554614724239874799557219712414273695749167771959299665294255948140581361793321260960094909909559997958874402846936361742776514095245555649837008915089359427158385510560126257671121645666661088963010481788356953760202555463280612555802482521993149561791997741849840798597609220000210443657440728786427576244909015971991215143246879077045914046243383866061490591172135318534240470159526311773683777754254079907418523826644567796875434484964017258691370447568811244974199202545265789213905148329867581328580104239238504430428298932496941650491198262857207760180282565362763337111063954231244094004666574979367228285720979610211041058951606004158047164452775622774498831847294672251877679818581905165172520527007052321671724527039083601204264176802031041958684594279503304145442487883219788623382204752834715330125728990033424550255044236956393829692058761847651004515018800508971785428978774546839970783726009831226836587246869729997993905085009193118074986237026400086141439244593299820992697330961842272156830112802419373589139365645651185463855822398452280657359689660358950286134180378471456825519454881109863285865273101314050128135698248960656842758343497611112164248136545519801533529498271373433276608288613003608680506035785838318796015142245536759166835845867342880102501660914517473545719031218067569739280404075266575774280949698111702424300645717820850367793951423388272451858126451633340547456393908738610553104641461045085910881986655033714934215908939794261283261573860681769203562032616931818146823607041087949931938993921075548129448856284274159840079636531827581417985218496088663330073828206332312871178073995377422132859856286794094579211253351411214405066783863228779956087134917349823575167107527050156692639127033285745146553002560376323465158789368120163021112998821037357161791381209352777011930961848152427220852699490085946845552379902689718550053933669927551190281463603113255426556288626109129699638204932923903744241378772358030546721425142424047949512154880140195955533025353608473106542748274672632658440646133168599046424250318667796515521138333348941786092073565969371807759377171887312811802443293256427263598565503872528331824652322964372045402021881284867568145906831047803487472487812202730906698094670102716796744470547501410469388556329433793688518439492436453090434225813586695843027921866904820423250760436870270220658249007285879574844504705995067948908217686398798310446205710162768747844535860369229276543882125438446574918564388243407524851942444174)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69180182227386982622674465974041335204235963949629854408368281964917434239054009787177518436790574081,4090931826597952004619469261509978020521178628756979333677284855325451305945144323,4763865307964085941245887323145,42919559551131064414573976260713482,24502408643805864739756103581506571,319035409433195969984249504415658023948,4040908328268771496990140013585,41216362200273177165284966242589716,2765983246040800711775504803677992992513045,13633846671764555065050944947489259058713172084624448363542,1424910032077909737008283773966163626570212579368901657,119868500294964702850999970746437411777776659658069715600083674954935592246864999126408219,329669233399487385192874699813278981150,1520660311892272555344859048983446135221118973433879592,1393966068029984366425260702393506524961834,581529036347038422503889968,359576132662478880435608991634225306673,484810984821808139386068018,53119088889258758400698259968331659977119247567999717388620874537861913651,28485105911572998069300,38944732301689286518546119238097975,2945653665003042101881496248761470667529278,329669071140206928759258548982798359615,40242806535665806539512814411193409,53119088928752475008714559636606622645451383370790511288142393583858097224,303082807363433277790512233510804233290,40242826342710419728417925237316683,319035490404367179230296297297333460045,33103121026386701940972257842306128,41944884751249412695007446593412178,35374433954285454982718207004646483,2384868324317345400682418509601883326979158,319035247253147302252349043048648285272,2466257062254640954353794096224,343615741612568149783125404800753409121,319035490642062548138483509866661944418,319034922496897067024669129619146808419,30993730514171086454726007675395172,40891873363220617479537146535255152,81345682545,5350289552529529970,265862476152207871757418897955121962102,6484263778819862223980580613737235672895414666746440702657779804413048,32845032111894328753416492180779176451922038310348989111791512279193500563139495206009,7063966806840012286771105485233333423582390656615651495130644424694914,38782482925964454494566916328758404,359576863383890665794647245082156145798,329669314608361218967845494937888496776,174606785586916585773587567123673919633760621910367857842813793939639813381265,40891873363220027454017541120990355,307103760197579040463297685,329668097554835395487708124712564956311,8177811417166569400986241360175935086707528615105648959332447511773604279551616613283325146569883,8077682947304014989499930941305025838769731272006197042656423881579725851531066442239182310481052,41216362206317806371444503172783271,44218158827657515724425747981049000,10397671041395448996962884086155635580213217277349796781225,1393932171823546971755551732961997569596587,1393965402523510928969375968092593095384236,22717170368645815765566354157214893,460772412608033444948000279701381987266319746130658148347294096559,1915045585622216253755961214211578569011801542903138579292897677952883758464421251614209744048,55769359473259887833265767543966330665124673203687369496861133650038103221,40323728142121831656502124059303096,154206999868885082783223482724126039226,40242687682544654317584150162840763,283144955334092169151083651287836073188,367551906770712188408509281501363379486,249910522485671580254054933220418428192,11419370053892349851777885149062067638933921062,2308629783298970550369242567064440167210282,5062059176377818411,719133905290838397033435721963342716353339106011131012848728677676,4179567285845836127128009153837,60628364220040410573434181367795252981657405940193885257874781631012150574,1980829805753255082056273206575,16876876382452667138984182544866608,1980829805753110966868197350705,1980829805753255110659413220658,1168735094615077829624494923059,3723874771755855343313703181620,38944692687610242995666165464833333,4040908326202736129948345113911,38944752108731538506195392974036280,38944692687609210050055631767870777,34401432907374064076706435740998970,319035490404365969123614758008416902459,3367337155829644667368828476732,266529037221828753835500085059555433789,449625587429851835046784892243782000885687659644312621343396246335537965178174,40891873363220617767767522686967103,265863855385792034080811748784039533889,119868743173034964696562363321634818570106873833688481272813105362944789686547212872981826,119868864589842538276906471897522680174386154340627963484152708488908425230497040612990275,26612502206824350103314315780201796,250575704163212074376734539846481190213,2308742106228868364888630174505692302679367,3836087548218650282398639882063341286376709448,2384864336146481127049509602777471219604809,4460688090844070432732679733472560078001380682,15482428928335142144282171240237623339474848274196786419631664114691225903619904118091,120366855670573359821821675439849275255676081698002117843147959957387267638872638086454605,1137536423999090175426280590716714974551473081590783310,233770213088649445038569484156686493743602114942973644921420781847016301675707444314512720,59662307619521615120137562291706792974063039518710439109303633,87990549450246190172141722799774403079755138472787046536846676,1227449298561850926896194291847836760606234110321940103419578671917959857185297786101431733838283985657174,38482962429329508009870858141770956965474983656029264130254698639626695188320229104469891925728185830013118455129,4991680133381307973466909810011,3683332814875455053735789928156936733980911225887916952013860173887100204391865692,15543137331220619713578666352272209437210600086649649904687941345280104206025007570269,1197407569992621796988929599237979603446725781605588318,1017792675730021797073118474084928794442557430872317279,1436887037817457748089497014806745706922935294725463392,111557831206892853670415271511649814334355347447228454551007353193388402189442397236039607411278355809,4697651889600573362854401147027489510181048722630491198203258158325827340959267296866190257866813183613214050,4697656366355126457729883460136801205502617588396134312041481128373605875950241681817568442740349111644986723,124842764746382058064988413668253375773796744984732137368133873588474278455719434207632793,40242687674079221885013173457952154,2613565988513689968198675762444252306152860,319700104699337437316459227463626202527,24097998596086336277165312290069923,337644439194155470975735259466219036068,319700104085313132611372577227506654631,329669314529093158359488726065778826664,11419337380805465402619957497878493444480015786,1285034502681264665417186798821263296306604,196739374175572055333279691436420505006,19554540726118179323931689991904688,455986130101956482273434711983330737450355396991182752171323051243162333814194,364229241944110232648155351159344733619,329669314529125799799592387015102438836,35374939041075038335547145779289525,329669314647975301553143210652663815607,4697625005554334639223148647213247301550123624248437756575657047046973520410200337482199826801750601871400380,1393932171823616306071520066909807509708223,6699943352157067342337916734433392718284511822126765282506608686407105,30993730512961275047298244552400322,6794696479046873177252178602487230022393698938550680371170499952057795,3367377053923592939476976016836,329669314529125799799340183236946435525,460610477334201814514507208,2782973838729114427978846281161,1619481206735886925697465799583976506983322694540402122,30506011845625926518959526314253771,30993968197449407847873415552146893,281815159004974888111431009471082798543,2931723717094461788736094215633,196745947043162869976695201307478466003,329668746621658108987289276138883915220,1393924860663941769688060285601387438677462,281815889340101017833975168747756068311,70000067407482201737955585682060278635543487198786269565538014549460122309529614962975541537888804314,143555184068549246434088214367835123841189698346062648393065331223357870349773442965426820660414488031,24502408681282565147809609071140320,449625587753351446587375049270409712994423563870176722293720793000431321619937,12163321419332162989346458090473142262475442011882516389347,319035490404372013900430986895120408040,40891843652658051479079243971468777,19554471383336483625744289860427242,291379607488893421475077611,1023761444536105039069858449225432672931068746129317360,218009618266481634457357403974095052273,30506001942105611731507565879401970,221886041672855499488966804040151531654620447868420477721333545336250915313200163104471898438625268205625263549051471812298137123268822056197727698867942056356003119358690755452415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6807014926244091134928222362563682053746889167495456877708003781398176580494634974224351812598522829595524657719532774710959663465352970288044700663388154220247535466695277343372522631514445954539197104899705662635839644868225456058042632311190442379408669757811001702668081749231957357135505129168097537069133790738590642993656922756383437746799850889689657097042574098874887594999156114764596361637662108365531549292558475597537342175093256867066361403135227433414783919740047197670670684339639514522634935548081421531986288331121964046416290605014082155230379295316330853005615246857315426494091151594669208076979800867984998612530630763365296501722524567967021881219268858259963089643932867194068613656622127764322579086840605294904332378749106508326894329066521401778326846685728494552454559327307592408491482741603241056368739764715612117240660133140658329327616016110825385767928938170809844770548788101703263308853951180101292792751603874022769757175160445639682874132973326097536722337364985436472645209562509847434770529062350276314491657982950132102565502587559625656283975042867306327342870146676179394712810060617342249600793218926929699797451205201130965569429220843758504285365751960355152541836545643473702795758715785908662354376317159872239595419916191507101579019284327062681986397774475895046605282582465367394914495215792281709940474929822510174295772189168074912132727149605802279364345626271640306097250518013391314957805402475245662292920091412542531408276833355214169552951542249704026524426065171862933384120009128870108688974836700178427211293526555882662096578143786926099007906559738185568824807114720454162364832072300534600608017718965057639839345025624466779816356181195557152018403498590297163364136718390955035122371387777573332358267376991099060204824263262457185476420731754675210424196406331096074378302966706669977258517970502549759645680979059325200805784833091981686021674330592417801929925217051515921408133779924674133449848860525654693302426736906320431662623655022883063211814757824648788642301138608228282645448447798790693064844198741921809257271983536712774172642752645849783291834066319865632364632815098661009584054184304035195669888830339495980606824044048853352800172059132442359301621061022942928743938136147724498786785804855170358752175743587732584551799345950223264885081050556408611870824474821887843773846087587318857845733810964188580511036392579253810582788827997502166439144715654233277323056688996226644473658250400059889405900358957658342689099920497417187560546438212181814868311424257339872501741254445679253359536587677654494880313733868245569812692898986990588743392137849373446604774954711430547388733074849720537089860898596046230126146359734248199855421831550980994904560895732771897756853480939903887509718266044714369502733422710424148586929067195496685204033242229959592351803286672122951163513461258961500084529355046344632579028623571395165428942358173130991590202168620148646700831760410554605090663808161111914771938636201882643520213629757511326141361007309674012189503578697390429257935982336477063011399548645371854742080110007703320583497590825286935907190064763127312718063914491813255350587067269445220344453056018616362584658519743472204435500691246582767965392314181334590167725066827300617290824559889543124109659581755943789310436835371113649667514598095548074237425090872895955111385386469870000792495315390531866086141735712909694785096424595636421208644956387572119841300993024586642029446399729997901356811099787156079018494431582013949843152970152379509390051279124654809553288845528555400604007850616596632690288397763241738833878846343591792106166)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2177945404639055260996973433078799273566063,319035409433195970132219861733473263473,329669314529122172579159477174830374770,1786182556517812043607743229800612681833333147926765261107188528007528219502813182,3307948677597569298569443352575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 14612310393166335355701464327994221579546153691460103374071816907252023943607192081739393023461402661325813069528092785693433529183183378821410197981585161071918033796046563738049258826556687243580582027630779128649123204200753689108336759359271070430921711598239210227091765955745361977977159183579053134436008005731520352453413982920907068520135297134613950307764245807072587309401484083880384971875916110472112082731832005809511241769089795478822956265959030646953148742503548532225960817550720029314764551234721352418652888095709610478178639815543179370241989565317928399327878813364468117534843198606562466127866707144429221520774357899113659078067520543392825301198158376028041846048579761261518543248289951849968034400712154316703139091763866622600407480264078570162638176034023645168026559293857521694950123568792278697296146502228444374157126114230825195324776185738854030994133636843717235425141191359569779155355065310892693369854153201402074308393407328464395521191352320365400141801787482417142619331272617450236419492824951556509323832016857940073436674345895134637977835039060642761032378858425628796879353869295714770079015719469134425386845070911786773595316224330398747287567248372464319230010721857683226438273412719522191921656597512604373888039801086363993713723192314951210174632376492170419554036171827330638916895793181251672618190526636152780979983657746912476395650904751661103778163853398803336174835355361677916584384624189716839083302812231639439178853105420187066281630898336337310346619153126110251903473196990384999826367852263897972748782194205504931963458196184885999297758056736131726953669990269904379297949867192802368518603327792716438421969705127139001871879565654824883640110278446832975652593965423923073880448810623830049757982809349647310263263571036582668053097775049602078096252509284395092360311545854503015967258195747638150806722004251893073835055106318617844507342182455550606121108470511628022109361323299102399242304187219086155147557929920918156844061354390316493045944671523980625090912876350914038803285263531538026519114741908668504784663629497540742726459914319838630871430626874495654346830635567073033421997702050524489314157154523730194868518405616884378651377043882945763588788173004519927070110903456260886348929858762490234448633499851894868312657495222684945451454310749267558423706242269795158360625085877412837578544185729453875470909821101903089196908620524389536042402742011143990102392836997487873164730946507632016601812490009566395510306522513720960928539463445362404680009159581102447391844471698858319737058402317128197464158305477242356709237180765874549876006713389883505214537160910236077916552832341837105820535871111285401066972300493639554440144184800655631076148516880344597727389560091406279732430985941862004510584499056815264675815838299302165952499181178117)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1786182555744654679919544867400634419265843966966103233590538729591529144731148363,170161630040955229409664039757144793166,3683332814875455053735789928156936734203940455944706123490879012588459452617203795,32454242386275208690027061110644822,265865153430296107435435792142007017576,6699943353764299649692572933236642882358468731125900432425557277810797,33103031866897103244466148121747574,2249015047982805648194539786335465106524198632537861185838328306841632660034220779293725171831,70522360638885307723306177148224248701215196815613,33103358707247467275141150144635134,2330413837281566153416450077927207565926655,44836993294501641100952231481926115470763846357185172928362464301539664140,265862475864986437616127232476241699119,2024938603241225522858227153124118297862054889882752146350217539220572125247949724277960450352,319035490562834385329197367881184059698,11770978615627803129438920995068219373981484655440405995828,33102714939736542150841656408187189,2024938603241225522858227153124115485524312021108229666668334560417703329994263486051301564726,23690844888787910139488164185743671,40242806535670676606049064372937016,2931723717389609693915447042361,2177945402286018432688543975636191039463738,1365044001117487929582151065568485915669247294114636092,33103121025177776121423600707838277,303084186705946492017031811689645089116,59181496882960028672349,21410109347354536209678390002103266839872151903,5120273553921439564649423413671,324351753429642197263300966270011417001,369546153927247477845391475772064571831,32535490886282156347190367781134814,266530741340423424796327713619481993696,5405865918963617583390274604614629563872965149975193289688165583954401,32534896602519042081426037243421158,5405865918963617583390274604614629563872965149975193289688165583954407,2493744722890731032029648786650718707032552,1200348843286695433350416832294739273260352816917389806,39593719908333662588642293865259503,319034273459795795980652983019463778801,369546153927249896139770577201442857459,32535451272199866395522819577618933,366887698411052666699801767680456303094,32535471065942753865853660563350015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1154584716128295080376561696586078336642579805056924925862846690669078504782198060464867959519000333902958759403108564972872619960801490920717818643641097485615593478189090008870437293301399729404576728490800010268216423239802763894021622359234852622469829690180464824901065897398382404285853401515870243978916639543158084661298476245879146236527634303647166147578652427750989410535518212955497505144714005041269940524344277168198934651781485713735727684935456749641353864235223943756415535492803934106416609971121116773218728149107291550902411227792918754768582772408477410264285851655300116373889219666938858664489319285332520498885531901604745879797237833310513830021931553949155660939650044482722589280842962938056013914852745949418983959373810677321817919703630642825897437698657109419461174226675490517449566322268942424574297705988042571187190356901731458382752901076344959077353152660572104825269394275279656232737478216722592851780169667289982967835597320598046179610273224706674653046354308768728694578908576919243402107926463226317614367120150112657300732067961578646132274787629012726866037229381151567438908141174384272021981599350629773745769888727975593093137368357297987957527895988126923864775538683169278924931590893684420200383536732505393038665186606313567613126468935320970722213685406641439667389285923202709220408389617104322031534036200232289279496704380683171226504769284410654875857071896592998845322355212843392087700063456651435503938242627489540295675529046931102627346300535130250849194145166953599675291479199762840163738935215258013508427449290479366491432775673352764655164969820087669743460102494487338891464586415817423486761314989149203031949765635187242033040686074297609532790512550239308207166320290634135761009840262664640953422591691914344471787881063692631893627494386922848951316605402727825052622709190087674346145814801939127240987519238281525855901812937056073280945802420150764254084059137793252539369301310788593457968655452044592659548994666835010462997800915147850052571110249799510746711205261911540178466574977046734017530787432896390249363065638102979608120224977241609286045055940766789893669247750482557946350983528945573397200871042204225524939914105348837844005614788518010195190574089226466602978654351976173045580881800457965952806709296737062830931462212608130491266492994867727896821524287945231699906816973525591200205063605776294794575889317980333649050915006731717624438530159438079110768740032836730601786200603325758130229507050374171193012500159942205479282537520553828502659424374617720045854755747782542401065217152670261997507649266405300210023362055983124289145086281068844854486006189200996350165143303549448346551322422499226146300789012581703530683574284271793847291723792457733330661096280224008925470496895475248092339361282286963718269444398392632430127100914088072646727717295666310501700001853103459970922202052673236705001423931373443527669095968200101339673928277492129744946257598479255738702269412474195466313014368)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [329669314529122172579303636350887535106,266530741340423423024935773816681144838,111665456140073215790834787913652478476,266530903649228738422095645185261478416,266540720394752939202307459908525367826,319035490562834385624309244263517921813,1200348844134265328300722841675235159295249404461818404,3971619957828740174686186480204,319035490404367177754430598042698654285,32535372024694096295482384353600080,60277694487235542934295270134718413548133047685761844351331659941141383233057860093179680162537889816499198206563,197397416435037008300387537135266275945,59181496953337362784874,186107578301714797240720796375417266795,329669314529118546244638725419421934199,22717170368645815495356973584654976,1617154738846232077641467146105391782404739,6866412190788766011679204807773145322319960300709514158725,334985658654325046490326663698078278278,329668746621658106478532082114384896648,284474345371284931869932608795559993999,9833242760254808829629743240777772914917228821702452454087,38944613459447729001544549563114184,257140459079597953406407261718470780662900087467499796586401225105782822842588363313652430,319034922496897066876842902878543684303,5405865918963617583390274604494837541996119830884950751016446941733584,181244089620647254530402479257503754628703964373716,146526913900098145605731018747100771460762824090334,1633890358512791833745302282446505175146614615094607531946219380146752687256927085866090865383,1559536248085075754493520321763952908472371795812524776,2773090875319465704250602136300,266530984253918915104137666288164741871,22717170368646996357193668638188273,24345929857865038429121458246551675777875716205804558382089475550860919764774639739745,157523659903766056666136142881540055982,1633829685685137642732350119282047600648577380037393550675300949300291591841232380949342299086,24345959509687686765068967713795259215536152502049600445149128169819334900994489721830,24215704449874046223285606426722964442266925858967056315564100794153893426978902204403205932849668630532073046747980116799464618953122815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1289287897411326971102323569758433689187107946337106770239041909941227377739353965901179840306434944945888756803696190420341313998870024616958123257479415009887604486381644452745608268374532780244066548538185811425471855853125842141941038401845788431675768648777491877249860438174119088167383545793971230665925612462792680141101597538162216171380148529504179232656633752901461154338485303521250980212577377151703009629057618346621795080111286607825060675796280309382227436876113912777068152909449419051932815902812654188288458939102424411680350890633083884814018667808191044490732565112156401037724525256228528197621135724677598292673408734601182696451933031796933066139328924762927908199903151898305850975556705363318095329468172854023291249541492361853443969162656105048264560360955837216928857302150793914441407720103543171535512777980740407938636886741808851582251914965830366440579706674703235190511128909646206160049315039989730378827507522669006467659928902660030382079095737089121792915237325315769797266462790796366603853800510360408308385249877027812994345877638718770042214470362939374300879745467998907355698239689913884204828278207443415509097949560924357615128933418970051818434084861231689902631880773129798532652589672697882458533709720674521834496914437636830801047656809986322004414212973249195909941777944075993227761169730231996164162872770263565916129665964925249742288402239466878080828085676129898114916016210659954217979661521854589276216979488755627104380912845202929907839280713298769469832892753556221909861542272237852940492300020558689137244317787877007067123048740155142472819611827482136566200665813053755864261383829857081971498092157395115693690842485076238930469922994303567039799303409490209911267742032460698823976817987928509505419354313867762187618466416598079855813103387155318264652443160195101541122923364652700683396011506645668066664205445993879171701001142974282414409636598583994445807958086264359302022856332808167937224343967554792029399865875898335786278147857918601092657716559651193196071028166451073089338559209067538572047636337797655927149756920941762535585550433676032089044809571992747877827572338899847478924722328771176717419064565905405672075621518215172654903747228727159796961481173004646615341020935688219944417079818356165972287351269954248799044113764996649960790414026103632636262138430200406382338752827547911902564260704272212254385867195023809688260272977113221462448248078319627729069679478727235451160961823049916744455177690096644498350524458425336318640179112428858930806016920711471867166912316378374209776418714007679578371027294082923944920840195484381275184859324484730353968065696359504741617500974284107291692330741704414729174242298696973059694899660523364178958053957248536415217477049968549684138252822910915215719411476023563479740954739915931035877992275431093886893553412600301067033336313138652063749053700757983993356966834883532027960283170224253104731690775233411979959442362476803648488548253306348)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1633890358512791827411597159112781377979215946543200845608003688934159570605985452572677350586,199442100303361528653851332920171826251047043461595892416337383849468357606692568814429516,1023761444536105019795484573144135226088179124683416909,38944692687609505233989608139662670,329669314529122172579159477174830376271,291384330431837043423716688,233349987627828101474690385,41216391921714895220887386479568210,1030860072586053215888464342409855275072249711814830347830531973234778573000416448642474845523,184171330020559239807726231673891012181185145611606,329669314529127007691835871762069333336,249915472591946875247150124504850408793,51026364568961755841042655510534944807723437102815703785284963,265863855356081473728690806699112015204,20608958621997099806598940055840102,119868864589842538276906471897522680174386154563657193540941879965927263931856288838329703,591081502415171467748023227647038613222350162173223414990465937787344535268750623752391586588683645628236914041038190,8411430915200847921366746894250245802045773580031279536097940006252276272870069585974742638667121,265862476033365629314187964871353050482,2700651025433954389870162534752951322813812,4199325962653197797225234998647,168832483650199466550328321366277236089,265862475864992484459050771678291830138,33103358710874244679941842140308860,265862475865002155865751830288581272957,33103121026386701670756280736949630,38483182627596004089217564049586884703392411170307403684197137475413199438221624935911513572233518031285445469614,265862475865004575045682733644121646535,15421809464638321307296704149352901413634581411830325314265973094816264287512372454856,284473939723092857803506472717915661769,41216362206315444827888706659984847,126335220226588712049144481160061076172448530167434203685363535912503991377727684887455216,704356304694294483978932868381541370200069110712205907944295376370,760352448953545230030732903828643803303963529650382334,6228783299044946482855909031608722763742391288039299622399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1290166567468538682107750808699615218311065072601815187373926316149441072469170244388903053750917869527528247983497145926397736110978446313013176058790552700889637761208569085633903711296217610276254992237796568209652340193027623113988729696138032865473079183633917865050420310377119308084020183588507198610405484735567442124068323073962643280572548873529620548020767889615255545052521920438196357842838548436400647699883336463144961122829128647383771614251612045909716593235732061057408447200611590810408695011293283169272302750825749800502162666650740059155130514435234565572661910194437525163578306010301518717882288493393854685212770202256003710265105849526754233328208077649322661188479406537373213523506894690744656832200966805425540708974385969098528604110328405314989315804251371151471046320453950108324061051633548993796618870877829148414041749997351042009567471228147767995332897959670827199981757030988208166708428772487350741527546102012925284652754006380057638352710748010770531946526898390709607041650569763168444004639008571408210500353771739517988490884776375844566961746684113010119343184672737750474022204178383020923154023103723503092846492269197747735630453024048830505100109244522904798039929473022072099052305028760653226409490872375121377496011857606804276856384987384347756434389002117035161146553848223569306090870904208463140345510122400143792185646071688450764536857818521420603080158202430911503219479401558711506183139071597999474251832906882331312875217821845771906561893359731765192577210296588398725534284808841045133571001929976791456819051874544160131036177663373524980063906733450140526509306225332003060468995390707841351027180071508974055586052675095961840838093514415761371689030422073584846291532030695019760838820672649159636492497909840585873386527094132761357651975024564855274259435182159987982307854381126514877530044579393449795717040087603059678420592636626929558522362081470627930792838648852103052063193410344061640103435245325022945666641813759441504331260513067939100368723656000585068055338789084376176645204744349718017915188479623794266910911688919312794360964986972146356300888371977003219957111517922621351868206430357310476380496221267575324210456111306562769014978841531233944100063840947721547080687120684910927868701912510778294721850054089733986362299119373253253445768921141776963773007701878682925498681505809636906045735018979541435700652462310180987240351641249577506812009394161274132110745262486134620301147425150888661973266883265763526668364407326700207932319439528272495246885325911873890191049047106413385631646464071113515004149108176826576803885568926119034850696196921193745592388415929994371206784443400369423086168944324098243137646807017325866948851588285402163466412227799450590665014781972781114610730786489003079540671710784145954191084905454140880718006057300588256686317713426396489827875496302079410724949194429011868125393)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [200727463880430218820755486520675608074,1436839539058758855902695488711045253046835878170404376,2773090872810276149267370616346,68633135922605693800766774418481720303509626841008515701856677632837834437783268371167883213956195943,303082807343626236128838351819945289440,364892720602487060701889076130604984034,72153503712789485809072643444960259881990679678184269109661887044554662637426780334515095848700574412805622998755,28052081023275778551733638072766799813309323437185631579590972475789813476,35374939041075038335547141480687334,303082807343626236719224161600209692391,250666150805136637709943450965603135692245750108464903650727491735017518749955135552104169,1860309400585792439603660338569037508684173480386444591351524358792916646912075498,28383364847921725613530506354156097035026976667849810134238773638532179691,364229241944110231762567513832650745580,196745947043162869976695201306941597422,34725872237705680033803085018441459,38782482945308005550239117730096885,11770990589345520778162039304636907936717157296526343546614,36997581385003233618575237218314017,238730393072003543075790678291222181215540849700590294147253560052452024499314271233517358,232516524834174782654088348184874753600090753396141835393125892592897987454767,1655305898862643779016312449829838001588293648456886067,2330412510568539635707036219505654175770425,36835223056044292600528628558702394,227087666344800146408205394768248056157588469133124748399634401282817960453947,6863499027326019389,3723877189607530601369071560510,4922330095473856403372745434943,38944692687610538269672136531519296,5031294213900246060768500819781,4991675296940123655035088054086,1393956762541558138892681367694000393824072,18824096663682261081863876418742089,281815159094112615569076440418923849546,45110614493072054311453581733013325,32454083900935960995010528359753551,4040896236944377834278802925392,329668746621649643997866837304199882577,196739374175572056661589379931584079698,11419293798740281965003534646994365485647669075,40242836246230291235576752327108436,197406584331815439165163977948061083477,265862476112614344452955567487149680471,124970879459973759652082329018492621436661373445977,146526958409020438641408290210761089463964339152730,986045281653322142272940788733523661959195711914506671940074496832477173633655200473818867547,175401249733576385264831178565276575534522058155868,154937372228435412004036954597371582320259500353374,1026786000390728498788104350242062258607405799397262272767269037545385425707435232912736790368,2700651025433954389870162516775928692483937,573444380658584772672104914567480615906081248181704412425125436163810008464947046837977468380320585230178,319034273459794587054833357395172796260,3723877189608053049712171591525,32453915531416259787036344963311462,2139138938017923331768635129449294862764920269639233475820203590741124586927187158399495284583,175401249760803626916392456764426500500119993984872,30113228131660724206483234505570974693376106603188112292258400475930272115636641998697,369546153927247477697781494385369196404,2461082268451173156166891621352388945880949,319035490404372015081148708402098087798,2134939541216948400381103447866258334625558403966778409268821094270160325996798454071107594104,1617079634949045341509134722132554647971722,4061278192931684774353580197065046927946361961246212572401857874508622856494524332,232516745824880650753419753019735160354049711192175075890868138762976289630129,45168411963316376744571832611213822933393339109998631655551516635266820037,329669071140206932301159511926477694918,1784568358337401959559376351820563344219632129177146098314995909475517392935808911470129326023,45515688268874944163629940619847624,35374939041075038335547141483833289,27941653081727129531134681978970367406070105693630905394708372088209024970,30113228131660724206484880010128301892306171462642056349435870479279880761881502689227,246687564854564652699524160082445405793603199217767677663445591292334470925707938326128588,372869223916712185969586046238255491021,218009618266481634457465496962221713358,124842764746373915108416843441819043403630945066914102712133351499337259923297506790221777,32454083905771664201411451020650451,1075181925845510530635909189915142648008552616615080711040003602858591734062729675885278993597360046090198,1220730064669130681736428717375778823195597920528798951138527790367212904608543396335012068768388091488219,11419370053892349851774258371603223751409805277,329669314529093158359488726065778829278,4605885061461677975443982922682955137370572417055855729636156930911951678217568001666480027818586970232301536,11419370061871612098645256301162674981303756769,364891908830669858068286241655034750946,35569520192866844157925,291385508555258670204364775,1075147476312782032715122251045837842612657328121926365628253631241072926371317746789967881991968617146348,1022711928802295112568482173169434707501134635248174882544047125066326250128403790620990646253,1022711928802295112568482173169434707501134635248710100428811860021723107366947351297134176238,1022711928802295112568482173169434707501134634517424063878595665964483833770262280793024374767,124842764746373011366304985438505977661157545061717151397580088550398993062221244139055088,1022711928802295112568371745227886058480535674039078117988250632363591537999985324714633996273,1022711928802295112568482173169434707501134635248041078072855941327477035818767900451954763762,1022711928802295132471241402760180285571639547830615428014257859049209237058012631776920872947,68633035741170906507915703034623969605815513243183332719989905903254613708812913089237422955995604980,124843250517356635263574021504206751837138154046292488361340711147848515147788473432811509,124842764746382057623276647473657293377975659025158377959186412947040072552209138129053686,37731410423494066175167385101582992873457629864674193419708908992932592504974550267806954564709861110625304324087,15239595305953847059132915459255472042177183655856505934184449931600812432907590707192,124842764746382059169267832447359732529746661553158475890629284937988235134706781375703033,1022711928802361829619267794055277039205652873542084021117671273113459567158421126266376169466,124843250517356636588709320087994999024610182942035492290030025644080957983167706309339131,124842764746373915108443816556138312267479761871834420461827999575158859676060737172154364,124842764746353107392138853425937775575914877020354292253112304135233759746830100769286141,124842764746382059169267832447359732529746662088376360655364240334845473678267457519233022,124843250517356636919993144733942060821478464331332714007683256308259512630968869051705343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 63004871844930440299945404556531554715474814017587276616663593471392138938930875239977411056295140179587434775841435958014416428663009114667626814821111191919927548714195135757307657545989852414862730191950331162404001649757668919604941026341313973178868148486257815161325451785081412825720064495665842654848184687792676334673677992553461486882553745014580141021939993327715376331854133410180760234986981369458011899411791874869751622871209798205302313289608181347858934384211673619583047659683824079557514939464115478170678049894039045224360631665307386311394417760098193820761542684555962930763559950852245630588605274812562640325002585521471770314963880858610377812938506520641714424917909803084847933747198524394063006885785737145042488347860988614112808437523697516680872972356440057589377843966007237557238041079197884843075532436558283851394197619003103698224907887068246548530944486857953494885032292440204838165517680572819991245505198644908273812565021172428688026031201054925102412527178539760481516682031629198550034457159790359934598980829923087169212830130452763277147924330442630552377562443616300057298018163406049360627563560613620211202598170425673228460807626380215003985980573018855535385106199313947063348914696232207075984369186454769262829210403072148078141394291388092902266656875571916019216025594258859009102699331265457351152942511585651364618657067343189933986168053025652225173586527385553716586362910639994450178303716002610041092949076998547031642591556933795184116667132412947051071362854250194748311291140950276852240719184917438975410157157103970563615836278843907137137403549187608273832737806320229940664906077420120594690971949822015241146410738498006439512868043966235894655222921698641904191396260774133412188865890953494449656407021836215166081660750362508337592681588966390979684313787313552666262944481121786252464901569719090749420534405575570812698332606403123698831706769924157032199932160884977235727172863950491523888672177170247090666801999904032145000281111038482280908923234326748646871037927253122120007672023326000092891797831817637968705466286873024435603839234269983941007766598110657152700967681825306068329926668130514649287481830841891125238454774723528800029434258716060785764199979328872009636482288866535114843848945526791402854190035573880797418289478275418565237480007783657792778296223467962086354304454849778526742534460996544845973251729438490033816429719592407655675391001848301266201484586595078523022911002249206887142013457479442176852488795290942596442300255634573392527433553210219782427879882397203881047609695466562809326099354399375591336723265450993328991578415565279079938246119207586675095666488666017355141732441888884927884596786820776928066277775178499950672833760138036698883428232898767369548751935563530889904717317973823345993575456762241913748926309003018184101661819829758542325588531339665913552303854823520735327447714613251406659849566199560375186630941113641563615284768306972412749928311045788291295695781804603408287070837482913402175516864377831067779081249822753908389889222880283802744887919809429839162743176993561154745923668343693989628064213174794792610286525973456406020619831109708291101889297234274142480150489607552030945490896523317512734760777561928208742958645066532673534909686609363755780819544930851077183478945817894230806739656818938345009880049485876594058132859894759996631586808)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1022711928802361829619267753602192198552101404439934684812171747138422201679138384135720544256,1022711928802287709112770454192214302698128138982253787992661246121143225974276554257374652417,40242836246227191659959081292310538,22718210291474798481321865488083003,9809162818129527356008302993248417612087987719813101791292,8311322829625050358073762685774909731024337736527088204723870663985809592145082087728181403985981,227087666182984518848667181746304955763375738080589852525970221419153200785471,149840025548574074247118623366972767952638531752296754289725178385828872749051461163201448612192593987,319034273459798213832436400037683013752,265862476112593792418874213611289979001,1022711928802295119806481628948748077665848797674848853761864510298669539989366820145866483834,316376709854632025208916515198828193926,32291636445128713828308099138693350,15239595305953847059132915459206426195635631625877688846876346352087562340817118439656,8378056122241100024197584300086616999385034462619201183171724317525490811626050622721784654866665,265862476152228425857535588083494824171,2077904025849292029280151206330080299718660211635347135007594553881578094622817325897367431404,265862476152228425857535588085914577133,232516524942037606788227915312880552402215602083050822015957801081097517803759,341209331581026076320907282306895703025343196229475915319850023946763064980845130292986197323755340397969734966738847144595695864,184170616396712887233433888560343615518517481220359,1376997623187579777367508482604147636084280316687558997,1860302161371009161951226988285387972389293676658194668705688614096816441821505880,289791500624486714044874275817917557081,3787082526832090361543296006232888563209619971855076241467544284810854948707772763,1786182559278672361751633715942580639490736376703413840242281405830413018611591517,265865153430296107878031549120664578398,45516262685145087701931323194091872,34725515690420118009519416777517410,1022711928802361828714642096888744262459004552065538911525425268014095964626401189739593476451,2177945404639055260999187096408658641693029,1860302161371440590218333312843299341958440333088890123143090946655793744540346726,1860302161371440590213110469936363419230507979914089246629392444143476614025980263,1860302161371440590217529843821169846820669352042719541841829845158902348122696040,1860307590671803497305571833904123270217431505158757796053859232625028116683172201,227087666344800152434517317842239959622886176928576591638836171411849432541546,4892628003063159413461057775979,27720689358843162887377591123317154513068975657943762862653246898606451052,228898022045508645119202458295469028981425295696083727996453469005749735139693,27941653081727129531134681978970367406070105693630905394708372088209025390,228898022072491635679789402647358010020742023041338121122103034137539401754991,27720662389023468392810560203372252398094198990902925128279286614904547696,227087666182984518848618117938639165559736698912835846494006437155648777496946,227087666344813317274444909620072337147327681903197754786862736942152639064435,227087666344806735256215624795903717270597452501177823843400202622699244628340,69180182227384993208304580516894862296293368286460462503148167152032289090491889622566326008008943989,227087887227643190373544370005957908961960038443734656373857883452525446179190,1955679380045853024876987853247552406555885950136769525140498448012668791773581650005118691703,217842817202090718775090141447265252463947513568504500819858221589570008040975689878874488,197949887686411894147974623106354160720310321464043399416565440954556668424725480925047161,269067110493000527473976828716840274742472902043942650939143165083135883887085483622672762,228898022045521815985294835616438065118627048264671080284368660177255699851643,76661072505179876753731413539559765717214189716489477084724609271530181233059819256935530014825612933073818102140,1955679380531623999455622002095520797543020706767724216682290212363627596984046965082447948157,72151870746252749857731026538743087991519560676868824121486446365013239725401835276516325656211393622662697199998,238730393072003543075790689809754082463983145142186495225197065196174576296747098769467775,227087666344800152434517317842239959622886176928576591638836171411849432541568,253650090223595357010709061955030791207418971621277291112453375833700220044328524153629057,315253780981579325850262620813303634062502935799456117106120587601834791813920715295425590509118475644002124320745858,238730393072003543075804168137583100462674436137948899306693408521078488587034003130296707,227087666344800152434517317842239959622886176928576591638836171411849432541572,1043087262648003239229044337686923720255103980815989931371144528751545610571239324975955978629,8378056126716948198928983605299463260352643901135825438610777421607693325646189148158177533503878,274537666093508181311086026779621956670174527928612534041258169821801588191533724422646151,246687564854567366576615656389766531096152256030669623564010182277582414445673397092886920,299843710674893033395235209,1959755939221891826321943679187715362047615277728367309573056667729743980006572791001386592650,238730393072003543075790665124775119366197269104364950053398561531536876363287410460076427,228898022072491635679789402647358010020742023041338121122103034137539401755020,40729534855809119949399612855396749,199441857395630394811362985955751327963378401098189874736633544100443811840291991875332494,38782334373159740248821775026071951,127329988116211331698926932955450113722067722896335150492268613716019767330234222714038672,127330109607136701433253974472513750638038830929196228051658831097986682889683253280123281,246687564854567366576575196721300587606969951700843331060331931814929790394867686192982418,5516497790049637529125231176085,210880291833060014464134395828734202405026065141442878774709871962196107051333300890642838,289791500624486714044802158846227360151,153399247507486072008296123064397684959951302660933648623367918508516675584050244987373246656914401690,68633035761546736766152665953557304070899248727019224318784597186426854282992369566339171274192955803,6807783138825669901521700139715110195315265862874307653593264915229087,6807783138825669901516584794781471240979060399816927572431023127407012,209885645360246773559703797061878106117930056369353344797189289952795395691408997287995814,6807783140432902208871240993584721405053017308816062722349971718810024,2384862342304091316116979261187822574053802,40972854390794690867549784100055469,115932666469622867677279259679001721873960961532490451836411168580436336915467112495933916545974544814,329669314529122173021881334935001213359,16855295417242537037542827394303999819491517885188104578355437346141685888869717424578135063013815,124842764746382059279695770703392259077323389165848842837312639051116354472263054101326265,14151936824905135214518866378213196077247438019030345827574154127606925590670807198122084001130938,1365044001340517159638940237045504754370606542339975612,1419776811216977822049735285814278093649551700244884164210343216084587043624705810987068939729849694970519126781700638394504553441726,319035490404367177754430670610466089407,26592140766311835511225674121656981716383222180834141184082069381521595177020080794050,329668097554840232224130352129383639492,115932666469622867677338553370543425551069603434416324170280352384242976403807918262757210676198386117,96427464940358704184798752240799692157618844577001920717662665,2582558973801097853045479163658432963999793900720150941231918853658463517770586672945340576317988730051324623178340772301,53119088928750867776407204980407715947452381833311743410021817787076848078,246687564854564652699753309756088842301628460562938560003587330586107924366062789073578447,109370914327870883434752394243353265314737435643926257829374874279436358733326203858989548301718137298,9879962753063011255732731792629283594543887138118534749634174978882408368648371260347844493814227,45515856646856240647176591671273940,13351129093743159549039694372866757447673630125928291039629433786423240288982144081225523283896793,362796428853671854434470782754044813591268680141453462491029785328048832784858,456868777524648972874609739682780440949395250671337467536624612130238302267881,12359412022066568344964129495170425590822402423430485387765,51427951960458965904737590288714271378948502795041132417919480,557762339607726301266411182617518750314109813498385828735423685618976653775132717048729140288564033497599]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 659330606286186439685243496852446920290767629338073636239806670864564442191090653180276732411000911943355675339920777736504178339613592603124479955871296328248233814993788632493806963620039842156524884523023266690059558611473109140854444022509316786270365397230113251315054350571351095848043133909446633692850116135709048816059028700445252942978188601368138896765866174380012261333401024001173727847579022839678249480003829964584766592294721649048357056555409965440967729149942500414510074058369319102714803396605808622517643817009278094610801308536526477636742730720950027677862918304712267310464268779206709655292908767534770350761353206367917698504712088506830643175250033801402436838383296809752400225086715756904510864726346117483732373333645370382886649289230121044651945496730293783734300748749504570832505034314104442147117736729187596875913632788532644156578084173522083777857966749740043197770363157815743072299466989582140582003568487542906059584635892124899423644412443475454174834856904107122926184052966077324454009054562742357828487706597064852460240613958339607806147856319738979132495437977176307098460218173271137237406588843958551893284458108484730255949373374706735110584619974853971026150003092651611301211602696530353538721874667389657203236717104627651874932762728901629120110500624326770955751327464310179986612878524444281182069654248299625908868313988351318173116107985648058902634439067585178353453562345557964461226786777464707297526935488505669299978730067149593695698099786153337384253469941404713978602292578091600418809603169357937894650922545838546807255247916556125963624444955332421520431185440502988203746864487850425003171137900368700016477842485955554774445452793486430965377285797882437524621605375581244584472676029425964537164605932480373376005433888419233079034616479257851120474888374582054491835531777604650175144497458810172659620362164145342283683752208165323626747059922634190725268321173526017875978962300454789289301335037354938299392928236058217969354701450173034700156622827885455356027485672576339081197949175867273945315259763617475915510676521497228715068543072897330133041400523618811955198195608540623261478308738819076321590806579482270246996883879129892147583510788850752234066933146878848228923828632726275213187390465297156704550225808408321998984824453280660255386166596854792786740166743035338345273881990671555265571117931129123519546721767640685442561866752117075358102563111253741570365467705693561032672198267939709636474730286108462717062736159342562757370359484094381691915823886636206248035212581156168370522778070391878104162261227921752471790318596603952776102872924722798192541722011391282247207483954650204445990031112791152950736023108267393648240222412325724985366196369452349013623607790616266741208228361999665312452801499196469113431437804291924800526503130767760673793678281531728071622298628114427990718730237606209961745062236980873276023835731062862334849001918993528074829751272887222732839356924052218711534410276628637860638992039989979829083640431812969913626530074267515048605850358243919232969040988195487166188747938003885120180469884178494472419048094523546075644402548594746675189059781204443819535831578409602905090605578827374097727884964145667983182514016162176380175061328602130463980209739258)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8544930112405146122816759214736540820650653777548679170242111801223369788913848343486007396018758,5608944601406641133932200066942601125709315268512459095063179814307277929473231801908813765238384055271701405121536076403,1043082289111956313819963452330683999120861661764339052077301222329799966670029279479546260296,147720240868310802231181241165947019859624221272598290247886981578977981801340566514019231,898206274649089557156628390100105240666450144039149520776157474060136625233297635823970447639720633674658,4605902983247537830582647869533055761184633609641203518012397942887465291946755815531424436709142146438409129,43833805884011015842730,32454242362096692441856261956840363,6700035510054199858525884989264232698658440900268702831563135307492268,2700651025433954389870162534790335255030701,68633302796592875546796138023135096252387798985368490310577428490933301581302517795948615142635744175,43833805813633681730480,18032270788566644746292071123844394825520988602078606955409248624194729565147214916531,3149767391792239343344633506228265028660387068398500371142579881248168936745741237,265869696888132241756820192842828229560,12383761323326509145981638241215522433653920435412744547264,63737391283963735659436968187472048315739868458697455225603594411179493594826637558220985062260572262676159802308,4035074530225075679149695486375938282069365029974217026851066259665213508012670651234921978750836956071166038143220067273,201066786019540246899481453098141450165384702376045407794418757503221586180801198385497516056273621688189293943935837489288293340,13493363596547758686441051529474580746689458691236793332008280795074314869492839512195215111662675689179574107043046512311655449978055679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 352032620010509247229939785159563075017678464360616839808838279585724350169554470627491232179674881254476899441235963237508602808984730705989197659476417158125339854429707194475713482107708650432650551117076105537931935241520164722211664763622868639324786808654164696584132146852332418066821457007283373119226537413607920896638438934171079545098809512631526883486983808922236723583681355477007023943448694644275973906775180257996998877858159752986428826507775295670468634205010832460100948458911485528225354401595087515936272200092414876391652618523766336723960148744272364259455062182155640933285185123879351826794162761807488827045381913416169159056216969601497061739428078179506607285112016044743138821794199326757140143411258300413373647430909851080752792374551694333920741838790365227465745786011573338043827216805797417280978822074167764012759629431151754451530711750433975204961743125739392286123893874181773000327192894008561964852142504159464750814521341860265103068657275258166092900149883740689475065069987555343790796716567050872019339323591738920754086474530250274261978059937061751964251117142648671127443200397568373817429762226617070271056162767640784694375483230037779584876599142904621140051386395378886886132041059383927655025217777609477921798570831957631525256655669788607689899792665415652761577722949309374985399004098163430771221555274586508060332060199637593975068528267210080032637827652874232812754820544724156198239134719273560941259720117239874933378089312566458817907860851812127554007218220395960100652943241791335043131539570561676600602706195907400962785368248483630543861902316238254095154966750396886756893010475910540331829440947446987248520474420490895033707049075836600294453957053903248537011598080840309276015775391821661305891667075483554205587373489688091472356626050233680094654876368213025762909317571519522041423392699876473500805206320851293948956049405703683205572887273683748399202377665926430167236696898493179269837790067347600923872829259510159354723715534347548508272934241811868281640381475246196604801051025782085969632058568099355192141212721569307470992724757831667299527433477164898024611755780343492248091260156310318251668907334339557346145880236463755051464763407002746976092301150028171213550189806743896902443823819723318882918952525971337580568000771832563945377026973957277621531926629690398740819468414280245368094669354320174200064373900988331329228510964502624695279650054284945597460458973721739182277115766549402516876703449959376802186894603985004533071911504534343099038458345611185478501712187652730881783636635541587295039775221324270525814347737079841585897714662894608801790113073002253184658777233890323084033577644148995797689891542864311018682067196336038876421825966080429724388608600243361612169873799309324445612842571611223337824043887844071534274528)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [81210061213690066154755341779324558121309593200872108873146943513307365040968351401091010643003288676,1210124212707431088350848877760364221177290435914124338993432000272240456797876792142451551340,365737601420709747418980086460790832614514635533036328750551300312661927887711981621575174967601319004758010635594869,665272821462549013483985775493767201205886371726739138048352032591082932140389750360951272501308878335117,365737601420709752067154923897024396514436849921692072531825272074462067151123162659707999684740719615788709184646526,81210061213690066154755341779324558121309593200872108873146943519953991827447279156364999635341782413,44645703298426482605558492688585523244111808376365057291112417545527331243196795148470059565445315522663777676703,81210061213690066154755341779324558121309593200872108873146943513307365040968351401433308406892047854,905533234124711115824398704196129540619976746259543046096826786133039884376990932594081148109506150114543832179957278542758438703438199710133759]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12855553980390030010734858051163976086210034787383719261716728267096712752282878017573097686677779014964394871307854451078696290991954657593273231911908128583382083639078778326310806836844538898394608409887940175266851881052060667523873807921856172928194696018683177438017678877803734944516991908898362195494440155620141788232107288216335895377686867165959490722966225249358617668125340386987967215974797331742008023867732104175434295146719056565556737178865220414330013485593610941168314235219154002916068288784768506124176464444713358232507660976599201987248651770003312307224807847896656877595945009508890570693788445101888927502163057094076557441085109886303968369809191788838453722966649319296648721790928736784647750634074889714162803379180076880130857322329874185355053269969093540186108506014246316934719365937170290107928728053093536384809869132386624899082819918247077708500636258852166495311845461432461854499416485394034184962840129331761573718630521602335577974743976205351129404966259214892696349850360213174380819998544590026357666213923458940690234623006009392328033723803281628067903771528747246204805600452668531953965339543461698835378399936111329524251268272678130234301355812291427709480800115517069207634200461328048155584791931679661298974025392036559255022396475109540986594419296730254468793129821265580616900114325138389839568666727973385105083906858363152338008076206734693356590654802612384005871915305934071526137161867313572852342048798318678909773700044731189037250533200525522165043419996287600503790488527313249206296523742036106038556865516103444767570157072498038300559096612311039702137019637949640379465088220746752477706090889737592109454335412323590749722185590004499607882826238820852739437922615612094185826225792594463701572236738908485112108229992211805811439459628449654160773042927242437622274014098259982387906089430996224357996647734440493072124866911342557866165601367542966659979552464075391623428211831893118596831734796573083142926858989755684567673286451918410676648651566814283162829732538299094026446537656384205123892121219652958154207465761923296039734736549256755215840254574842570257188569138423611947933268653914850639252243376686903062615520813101702029411631961744429064267196209805049189522671999403067341197743421642412490612014835518972935225306633892408600838426526595854975887772030189378660448005736502947864422150814758562846083558334621758931716488068770017987691067847648107250140258622330086431964221724681097318345524504240659420336530090504108374818165073937172589800295223637333486746104665601694965937713194628806822973816402174689216631496548446656200493907291695668645471042353484118953410635899519573935685996317860436318627228189170571315036451945317383939226038968268)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8378056120747855186532352715545116830271404252733438908201147016329243322966596027447144221880070,69180182227383499842109405927283791942475129141823895526345245972674912076500155086737267135256571657,147720240809012586677635602163714016469129749247478534302328772806822034290034302831931149,45948917949668492427550722622985675385832432474746257742587207782356466838714770712118853644071959176375100479368400973868817,6484263780427094531335236812540485836969371575745575852576728395820933,124842764746382059279803630237722928899941844825826316034862888048548929007140047847698310,147720240809012584027203232148481960595924116768519401299306437040958171775243870667911047,135624698117294732372910791375886229781178494469856712861638540944898148371762789320870740111236018058,147720240809017110910400850314087955700292589083203125053282209938616674427913487746445274,201066785999354104495660218247283301935362111428456411856732403287328563635831840284778272116823755362530897935145158828372373503]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29650981824334109835628339672386282352825640151742541029732056962795656072419851503934801937957241341913046678866802059535664786817562325960266296959095531066177276492658664930500955290851959337873708198444917315142186538480805776929897662134428068712053066451841244737060893025306765254511932585715471927999939329471821351779888911255767969388703154055497881275236131157328759725753497045960576791987980938338204045549170214953918044041914662707332917987451406357474839623351231199417142741816651956231467390797426367788838387763174935345587530709943681665092614149922836757799925543800135673175220503983163774095433347757890596416043311706001375669317340634936068438956768955523693328052407924904905816794122794268414177281157941440624361381578275992697879249273524488288553703190318619711053186101819661331941071107424599448475968769424713069134969370605051907026172258079437084485194970622296987024450930515374741921684579654758875679905651980755017457651677571010256324502818690500436374174115736255422933004779931716381082955307266522338479007339002154946600133627080433523816486532991794411607248448740000825601611367540685902070333321637119222239899064836424539568573970335715807649689507776975391032910767908920135859920528430075641040349919978900890784982667523785125246247523409657399453657271815457828102477385153927368873180352642929338582606698394448641843014120301602589279265880130394234503552544330376765786808806856978387609635282063980053192690414692566404504698507383378800201392957616385577739616280813649775300425635490620761855015170706318659392418640391493584427684603105081350534506758618934332349296424470823776503514273072115565295862415551754034095111738816011801569181879619519366474741527236172473914547074126619898692211575473260454615730007704851013701016538613481111441381957825327235102113970805786938462968095770411155151586436332199652591239059105142051926122481641166196559614969403277345182750057835218612373016920451472876185465346985622418887225161417880674168804539138572620658594392347141711475457484851021422095170034477738673646573342961867452500818918904636967976206807551210906007435778305196887265190802146115344410766001689522072980699180659287971383166479221558389078591725270230952695416202894010699392271037838501351760423302322861228480872872697570201369462769912358582169613165548009889057951268944163181520117442080983790160118711398201548368309106888659447486137213923061220515320393519142645912209331355349262211896630972628450156549934713319039640036593066426927617608346516792529663971657545935801753135434839337581139708021295732691892418977920449489962864079902349880895032274233860533591848607617836254535217594733735222949920108764410000404877476468135903752082965181830660196407685662826611977961198693525193020154219385276623682753373983215735481734954212491036285982514092)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [684692230445442124652925993678427893380067862977689341178600711531128820619649233095865156650953655239575886767861790,18032255958131418948633207049375239329095150835713655832972119099181616541017061830688,82522998089084906957278366507478712257220114012913346101050126670404116310706677947915901783520688523788962770983,1022711928802361829620151338907426233891608587586101248162939125513794239229801503648150728746,119868439534665251703475890450934880823523427591243508377828229341126031572692977398067243,1252389994361004062564640208081472282800173,58660104773191749374289055485092143400702071839401478140833840,32454083900935960922952936200876082,10055593900397412064600694060604407171496862335956686876019300647970311560918154251471592315394398327304368183,210880291833055487580936777665338335604767173723219408385367356048746881232214691703959621,68633035765620807868815062215135323087649973668403303773089310765197386723668983770213994717641814124,265865153628366511802365025487315022069,435151576504346857289618957372365417581798608273441708918736250751231537459467,70000401249177129495903945683459753299210555615275971792140988227291128552951435612474387075816337713,12716820535145470196087483745879522358478116968233995248193101331798311258731980278993198180905310,80356244832620440941677802792918658559217121908442191798317420,12716840910479801608490669848298283719155723868136919047959591838388585770272073583488179143553458,1552346257217395754372592292039825239287071352815979466233770707325645770608536574389207445940,9248239831052040874814414519710028987037296377304078862388982793250342029218106006193277194228650984725393917,138078513308455990761753257811683385087494647332467914168742290151899005922790459150117246614033150463]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1818294554367728172090861585829526610765646905776870064795324726942285193677581457226079148556747858585110007683082427353757396684338970384446488762609385335233042143528258041917696278527452154769374944533222527898848415041050498905025520989306253473476310888540999302120036052446465289420557328316328675554278743652828719188179962596247583726469772106858548464424411267058581604116164620301397252068655656231496607179769990646947262070719089422213839095509870466769228020796046394918303714535960266660268079311964236268520482831410069922844820673076507715966307591279892642505710536026477495238889239944467286539456408024380691052153328365875964334249726833260068227904558956711614594687424121082489564942429947443893967232017438631486395764165070514560324213102186245172799684829025250962760522689065744597886554280832296202948623908719863698614179123470807328242993631674598025353999545081262261549269687873790598665031115540897183392928753894299713263373674675647721766865242885620583124292843552394234327077574629715025551085569608385678547607123529945580345978472736872075130441721220397577480370524253023789895845309059518455325064750211008812552218265103917935118007621337688795921738056165627914170729977752648298222441090707866544509071597065990388424425359104920531672064040577321925553484424380922019529294837936327779369077068719578381719166589158031303279275086871610035738756005204880659276264590433491525286181518165920058225357929504925519492966396094081289238768471320503819355030682544897302074459103573534920750958844021083078714757413712225695138837675357289950533607480251497114338366991804624309744433595862369805743507228295600632229073812522340591844831687808816730680918156740412186836142468709428719792496973399363819772405335228455481082108773535989002475505218223699846253039627535792265599671996263375220200132839278862483966629484428322599783004837220047378133059691639141982760224214518024135950149996675050459069035292644027667748944037900331096267544937273534887319037885962403478101203513756900327537304769370419345569871026477534757541832398570762921689805119102186385803139187524184514337869407352930224681717505439878289222029178513632610968912086381483157107256730336692556323989992212803088654294784628282080243396951332087907237014474831741601702352039973248547257284844393504431331251820665798730506386904089520188131177442133930458074265840726810591429999658384838056665768740800757402584472376009219553085821924246949990256429806399994240677371528794120503646969256293535004362474541999174202225072684025734192736847950879303137864183504299676880079391728255396243650765439176250022708666318784256780613584378242444509796172440181830243727194294713652554468911199373293448497668381001408894176791517746687871679444634241441843340633226400703759497543881686025580427063699684213559510302371197551266379213644956472858974289736341350528396736116438900319620975516419003386164)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [12716820539124906056890932500577595018540590043135861411755414490765476666676165485061360452744131,30911650125711146744154470591214535,115932666469622867677279259679222645156923119399785779633586295210125567196922911412139799538997670858,139216639685926737617100394353224739095785200923599,32454242386275208690022663064138736,189495392726732880724831396594528701628646302277307747030372860421317530198032936230990836,349999804101863239679069437116978860430667027059332582608165590323177432499485784236921002233011631909110419001074322247392539647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 460518370339662937589717947323068508051020544580422736044527111143723455607255706965264751710526119762684769842603227125402486097692220218194733530004518803923708522544210622251105053637066578187761662017505612108526426470792940048108736333007416136311730679281405428405168442622853579547017835527842599136857538959228527915880192778011479651472639115347003008718833788730831762124770705967165680707718756204716889069487082108504581059622507785123818629136576281606520829253110369917109741289687424572533821780286094342711914945014527305777931395940354707192974347431416902334036709204390562196477776993253490401522488273305372115993202794807661269911764682940657255876261113739870921493281439147964445986047095023047827582826616163317196352259528828499780173463455239076834948254001912384574577012776864955544671518195832901308563154226228704210442880780282326588875498809196404127482037905008454630438855412199420796217625920361837637550510406544055377237162146354153265873822948654429885675809627148077823171169008193727162983713313553394587588202653268532395464226383575573191548745203184948735644918587604693924876765869828251366101939222818885399023678592849309255663960922916955065567477488161179156987275379902811563462148088805386267000904163691542480017225117834425409002937660421270155949761885750945643822149793727727092101598654299971671176626854019931316615372417191132670664568908745988163485776866277195625778442070693665709502037321045307451559130431160914584819833586809129735388953475770674697368377785246743115006813437222366787403448403985578345429943771951343723568346609754875207232390926349800009332753229137356577518850501537154658336024430387701582710047499732939566619999117952182856548101343221290287523053751565709806740576338258821588237795364271047915045936420539220526605345851193058160677457422198458015390899082145899684759787529053490543095669404120845004958126784120986465278030977744830936230924879800989553414527963833298478529253838629255769188611578544727074958420065466625698046227194529153510704542365881140232854647471312273601271386790316216654477135391543646726411348174787560170676144895038310360423524712384829354578204045212823797209789959276403735243073288467597020836988579005676525080317987754755161982606076435671658976798634830909664861385498072951465308892796363901089181408432743774265618932995487092751699280458840523761696058155932331256094366201775100918128986999376340416731901469576859562008018105552301786955315223404985402367763542974518157468882180190983861664508774640350637561182775884862143049748225696271511798145727743588718590403694464740913789066085576027576992142119006703761243558244868278921978115279217545203850643299207977978220239970878229897552816164755382849531989176794177081151346207548971935228590080305186805)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [13350962056793100113769927643145321446052873714413861703337040779823165474169596355362580372927703,4605885061460609835245505603036497302118198485650958684453307241842727112687516365570498394120229567307298086,4605885061460609835245505603036497302118198485650958684453307241842727112687516355666976751473438084967806248,562241828791578349028992383183166174574975401080439292535804106670254774335639420617466098158398332843306,562241828791578349028992360951085703685773060474727509935165345985589327587244752654536499769880587908395,4605885061460609835245505603036497302118198484005454127132101199687801492254820040448412660352628238149858604,562241828991965658061332989664579315258802512490297499923951409572023124621852676062056408057427320223021,562241828991965658061332989666388566653135578043790796564712158132230468132253309875172932807550962873646,289755376884191438381044341534546520753481245441243104397615813434718594553909135209970664717997941545780736654844425667231200559,4605902983247571205364168575871684970638854937086230282800703632265591499848397301448549344074387138606642480,68633035741159466434203171775288839669796801889702062077124524740021334757770899747660873972586755377,189495392726732880172233350010279970428062537939575498512885955638003379550393370058798387,32453915531415669491225988136711476,2249015047861388850572062966940201556359602583586775287980831261033083388707333023416080414021,853411379805504950958301654986618543125949573905195657094869295158367474258814184222652665275855799432533,1113257313056192604336952233817523714346631327301238525894672931793813676931525039346793668867379685340514,12716840911473962295506135665665114827765181426396763582979729881732218600522733219546140636624236,83580594536797134357046630087698717449098215895773151430944533789156749434604605458116582875445367511881110533491,12716820535145773752902472838560023056357347576397592680079775472139331064331253146654942920029569,104176193823911690328468130744814028355104002349020195459261184376559302519785975042955709909720741262,6991146023366529545738811081263944161722505062386001304444707682951864462516852161910914024825283597725447613,104176193823914675907072763686207402338744781902325145562449436326637503241056499957813439455196984811,853411379805484567170810927061516520285011987243173441202267622412773806242086716014669222954989246330367]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2846632682352794599267732965936001957542525093513412806416694260022721776603273253492773180434775407227845540440433048966248422048718137318835366904578703072710578377149165098358995395232053803387366836794819590548137692101560766737488116325696987983345668740409702213986506994064869001970717007175052214980960002889118740199004864865779817450248637792253474571998864208330279641573828926501494384764233644805010855631778850453188268375462817026714122672737600288095542617395824629250165718715445226351157052254569366266525464996340607208817105235209063850606265860025092409749815825181053850024487098951904074281591232135019696021216566281471542822627142263412117360272397194859207608977600506934940394178908029140549329410710397271408253654740909064976331049526133743208034616995571322316643848705168922661585458008414045934120546752809308070354054426452766516698300094279505845177625405220680840145937914513954751998419383545283196020200411041008507333474549505268081023682669330396150012628557568960239288029505900159560391890713583165044764506674727268060403338244748495317364267026276202105395213813800794880900602357631254868380613886531947064630525239757609572358994009388436804774653037279488069582408343801227777967473323529209108793529507996493813558701328726223102562269366563042731425636096218414683731358762373788004346450125336187587826366900841353146966958404862509049348743787338014255200115032466864967195777357080741129233738001544851798238532362084438732889063559243607754524240983726693120812722731219023367641866905025560150855667585564142506714654391629673208484100239650666106651557495629307917827137488402001838804930004128260545101494594085071173739550765271383637471821867433329565607185325881370504822286929262760318852532051695385481197077506713403258538211390576336151355490950837376510627584923678415683317386037275393948423638284032901532994880265464869291825770305639008035490222505482929477236157253312846390509959554788707010947197579488335831085972523457366469935666767478471988144343327055447084746599766253201555750834802514848678249538385032093714739916616935725055153074011780383952505440781590237460791012580632393493611915654815238980400261617262866448106281640270450222372910978006196407089868599396025108057962394721283654718107113434766418330229410498602860494297093209283841718549848064475976991665874584619129404588959467188919268626429364303266292384657209064419215108333292291586438932663682347481555039707774182683626343578963034547974187895177018472637479325628012243217629667437142214673456485687519265627174697503127128299069620320959583848368129547935225438893910173058338619889376388135196633165356720410655574736526826499694200092312119592397683772519095869124027269698279344775793977067122495167401527047861707878460458068424286009600141588604479098463359733045575019364431803008695835660961058732)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8444846463303832178748117738878767370152999058405818176653828997807318666054971996924288298399352,70000401249181606558513520603399352307395709808422894794735052881011736460302668186551438537679550125,303082807343625028236126404740601099950,168166896007525231427820977816299321008,1030865046790040807683625872450832527360473718543226677444557940873045229903693362693996558028,369546153927241432773427425271039440589,1955679380045853024877319042707448504918479918957141110245836691998379283839325027715179362000,319035247173919140918676326174394693329,1022711928802361828714642056435659421805453084059560404708499991938105295120876009073899222741,4199315081582879372452476204760,265862475864986438501787129623377098458,1393964738477470030268960284985138249742043,1393964742452891640854550571933619435353820,1312278361224503810216120075756220161734366,30113228131660613778543331361107696948440166885525561251195556114483466631138293331682,1365044001340517159638940207331308622347338445681342180,185632118034043789746068620364644018324389403572125,30506001937267399695855024682579870,265862476033365629314187964871889926047,30505982130226771129770626296100768,68633035741159466434203171775288839669796801889702062077124524740021334757768481896021644713700472737,949720403719170904860715374597125667928926094759971255372599740804654610519989757151416124387505908234167,15239595305951307068197589862404065477352763309880512580122061801253346256518503315410,8444846463303832178748117738878767370152999058405818176653828997807318666054971996924288298399700,101031632342183960543217971448179865557,56519934596930983405767706585952255626336490318202907372130862324886917007659289732538420625863345089036513556438,187581813789507441746403907233428015967714256860970334144170224241103248862027392043906753696954386917628535254302329343953303770643640203223,14117814964212909890704627625736155,119868439564326120497897188342720321984822539981244763044139598655153647944091087829219292,249907196170496579608911725620235089885,42837380088779994282434530468149214,8378056120748948048955491748003243394396588562712901561376170555565389369281269222526500196595684,66172378704316977410343347091670512728984303620424101210985976072398759519664548409620135590540883942,124842764746382057623276650766273444144361348358503284144519628888750210233004632232703975,329669314529129430118718044039682734056,1393929513367644543281140983476786510968809,274537666093508177776920081699525527451212000217682202894582283006808979725009668767496170,18174306801769564702742519849170923,1614428571591620742099022657516,1393964740424581352219520645684074373986285,124842764746353108496526130090655289790062166971532267748437313111462497923779817673701358,22123733201684182327859292129777411149814839281,1393964741803854533537697172403905852880883,124843250517356637913844618671783246212084404759256848529015339913634023422527268264097780,4496487189458531811587967268853,562241828791578349028992383183166174574975401080439292535804106670254774497987837593316947834278215006198,210880291833060014464134395828734202408019220494696567951191018499599054675588650738661367,562241828791578349028992383183166174574975400879572037003430322227514830597512211968800121352431153035256,17256404102244386763541579405731862690653623945595478174460554256629705153081394823436312110020601,218039862923578094647337442976227371520047067324984523464886173531521610692602,217842817202090718775090141447265375084546889664899105691319710924772483414680582377453563,115932666469622867677279259679001721873961363487737744420379869768914535899972921492641647485734369276,115932666469620378996944813798123841323447866570788231107464014683224665991325098312980585063666694141,115932666469620378996996688653991731034156160137291819901765263351844441189707376661300452930276046846,562241828791708737236814321616571672042306199035578181000495398314312975211857768309801150329198852814847]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 426366165241595670372152188479472201554895710300218121629056395061175729136695114147031804649797378974384950822318714593899803701720624806515325685834453618982835112026622178896362425520323629346256918642895489037362931736503627498377399488175224252325505522343323551196361842841206312765906239304470413633867402162940760186593317349062341423476287813691705749171344838500118792445035552570832307345271991081730137392818746365320222646430374795012904559036933906437547608485903645680902964506899808739844888629533440808732645764738233318792982460505971897360415592215613653799807916917830570913902345160242929526386601884320679808839701911339565661437044589758876430310426844931131039335998216349310342470673387152768744676886737113738914444186043727105122759931551383473596731220416161690006575551335632324207420396741539261908515395620517694889266222436980256846010330382032731460224080978825538107191148031243211712812633863653774027399417428411839209712653343353742645527141983564841287120740114625112599527430369515526963932068646299883764575572049730460229666881239343375422062644717618453193219624837950871759098769314986289614367783276953037143158989943866910340445585038388011384633993246410454834066636317868073560146856179993302178558463455047293382102822413728435466967350084759505355220269122370622155886600336902187417526647172899521338547091308571674286730943026392644197768507452553759983198857895134139414394508426645705596469054556650955402083877533157730557508653540575680919241806551535110402587385868357464905167606134195170612871849102808289849362889987554739635424356302868281775946957879472277295590218899147163772940187276711172750935744651521950258894172327670036763628933376551874141355674457108416427183876679136963675682534436481731996681207326154595583787515759754225164258407108610809369365363963777112086449887658863273928421482041283710817871985837593205869609133081028802157321142088734372616090016892396004574736930950892868920451737798324336985530034747519788651439528465956624842360702313444879095579146869941298231738661487928646382629541410170193603372299755392676685785624327894319873156291412146175321527290134233451460792306079372885109846599710313847713213800339768413522435298482512545450492425100245667067659265590296623199786755108972088301578671177251322591429574992253757380895086340299754456505284893686476988908494290122548374962444257006154293621246208463331430643998522989884883387191872478421302320497901676139319810282861779332619090378202534656803375451649246453463233623506762298398573949527507940934847708658628824786222204018543252569683912003983891554576021713856771162014121213792134771112036401864170447115126528716417054520185639457098778005388715122924502037535404999052218701162643463752532386397274712553799393863604988412619006999973922098860696385026830723918804375620114830128221682212944886860092518309294038956593622334679291911167617886935769795566725527153495484976884680704054325367266587433201547949690514044895149920965328661920659965374248173565774594012523595201282976165302895084)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [119868682323822568535149173140289400429039986766499810948312727598097959883528335455172609,14632407510232247135638326799351733450810545210580504847448653081014778846626498230274,30113228131661055490304589443518129149573185962044715244479099182753652757072687151107,265862476112614344157807662307259987972,265862476033364420388494451030402545669,8544970855612442543175024152389082260213052239108018372929502773059915515231192564264886509615110,160190229641663062770522470176761591815,181245383063859464142528046712168997722416494426120,460780046544660568347487832700455047987356671159762395843256236043,37731428802841881310192538993132652117574952496592142645049417589628542570853859270149813118209524749723557279756,124843250517356634380042649328345984420452181985647246277426957740342489273606225851955213,14619183990008027143481050816229259105939120184088579350019942538626974439937891355938367828244494,137805173750050038755277754356050544382181144833085907086529879580519257911698210268566782603224528911,8378056120748340913051815229350925514599053522919956634776589290127068697062498382022114174679056,981076830276550444788971052619166716287384292554439454834262102492177608823783469074975101215606562732049,124842886266939342055787928744895039088655768194252519625218438771198850816930815957645330,15239595305951307108637509863130025169353285940409958590577778435064204978173918689299,981076830276550444788971052621880924730119924241181455092028137110403864611513427383334017984872071673876,1022711928802124655756401608604788715750325386566557522631294552663980056446025744289535997973,137805173750050038755277762500111395367894069567599077110137748521266122709744183733302003166466914326,1022711928802124655756622518411072768104910261734988247467958596867346547690690260286620940311,124842764746353107833958480801573896267032306442726313462392044743260491584397047394056216,124842764746353107833958480798761705649721765752084412333690141378952760545625250057009177,981076830276550444788971052621880924662708536831741196663684614629710341742615083973204536141954769074203,1022711929045210241727189985964932412004602611080047773523604839756304194419298617974709139484,117573104513213110559977092354653170573031595441152208558172692934196224008267567104753903266319939613,1022715908602554580659684195190787346856188736459417812863524204153519815877517691176121120798,1022715908602539750226004847052445362303624420603469793268769450158153699724140927677313955871,1022711928802124655756401473785308923967079734439721119591666732078293633811209149992094775328,1022711928802287701874439593238874495093022022997946953369465473804712836051708963246401763361,124842764746353108054814373772702750414310242103177204331101143050389156647968399064938530,124842764746353108496607023098309399371930702644106257294694038668033249162972986916059171,124842764746353108496526130091459347305445131376893304282272052818464847137770881834661924,124842764746353108496526133385280603525310448669030103058570097338350433644050495993657381,119760355270590190075410601321771438856769627081135004616299224556242050128272565928063490381137950759,149835052703757065342495375660007614627429743116984550592700572386963238016588449103761393709217855528,981076830276550444788971052621880924662690432665632264884684976673281499832928343999657333362849990424617,119760355270591185572053035687378461423712640195197171061494532037138146096757362623569196481922578474,981076830276550444790306659717367246990646653416995576887233863704687272307119949950287672508177226774571,2532112090638445691756308224017759253457822466439876556091390441981872466818273789043769132869503524913447860340992882732,139445611793637297395000287087064942103220891159164991775399399442346923670452843594166234485692151853,370973787425710664049452713811039318699571280600751962144869170694193906406506944939890761327628198653250157701131711209128704046,119760355246145758359559814405582075032956131531533654836817377767080058546303970740742009994965268528,981076830276550444788971008155004449184936717311895510234448486686667574076249504699581465298226668222513,173312764309679707016615335567459107866982514369612614322147563684890399472789446190114629393487550138763098708355829413682722866,1227449298895664090886534795428951157023943907726039828679835834873750451317033367478120099686954964203572,573443287033259042840423639511702857589315398596071085377143749530784869952134285795288512090860479952949,8378056120748948100830347726320898945964317761004763135448095742169495623272095962267810521004086,137805340632189343235503359997649234579753485661694687759446554861182093030457860790321689089284356151,1419776810638553843201102993249326803080099099926234277401209740036822548413510034277211905288635833446666622334554380020811133204536,4418605045214235019465616784741884536427976647672413271434564945938722882340983846969569881670794261178835326460026271801,573443560773404663525328182073517963745809248505768245530102603493693863918445235758385180669996213319738,8378056120748401562158291201846326095781519217834649262814734327245535870043663089893660558473275,8378056120748948100830347726320898945964612000148609386108900544798708482635350760179269772621884,1022715908602539746603747346600812533055165379356176135959510748439035544832126377772208732221,46362077755315243771782119027337363734489654354613352954414923988045236560522176759298445385991085021158770521280821227272254,153389502046264323639075959948487185959911352752325658848100882517198291436706073673582547535201941567,2582558973801262989421764883012903681663888125598366069952725172013948068540409867609560828906611856497097600130909059136,173312598944797438870721047008787520234179064790004249626848973912736099229247537239510238800706172306355887865522789292498335809,949720403719150532012757429209681828125390266128923357448032976145147714216447218086115598725750330603586,25260684688569694804472538535493062320558406939142586427568996083381140590193313456526340048417347537145273293044273392181992061510203460,82522998089084906957278366507478690018805716861393352031916948143398135187998340014663375537811861428888353749061,152022470343274941186343140628121881496764502701921423274308839856391428557808421442733365429304145990,119760355270590190075410601322323672942427761678179994752461065895584065357488346643320668924034529351,8378056120748947997080635769685587846444690673291743844696455748203115838971162791351691425986632,150928678066148569786934492206850536105252175899506604408169161360889697083183669182049153743149185097,139445611761043229803939287583848922274188614093007759151286268218390396691387315785560810081201797195,2700651025596312709157696959761370859452493,34239015205649089571513020943808590,4418412956075095855569993391457455424527980318547619460936175743299371550654265831097388570932427698626015859138860529743,496666123736411684306620753313916769020148383789144278395845911156733652777040,150884010959537561507042364116436400211,1377623212093745731061033737145706190223444,329669314529129426577015239489002944598,329669314529129426577015239489002944599,68633035741175382234977476159562007568661655217224940104560820671950597991269022426713909885600807009,11672683393461264357123757321851736310028610077926315538530,329668097495405808169793517318850492516,620653749445611313602649502665089321980864547365985560878245406035120539299471877916127668151231004181846310030260338,1487690295920419716705034289109653507845692311258806390,1075180558813807541253456457101250699495200920004599564762810948722222540051351359214365563416232212314239,1419776810555780608146080280472166862063431347105613066741424053536077609992861634047755142435018171893977014477027123089772986349699,573443287033259044829716533268754675226127593632587938539009394791821356180366569727321380835803917301911,167500090717001508960180809001096460442,39665890239505554382786511618682964608329324533772335158997206809594423893038525974943524456997023610995904363461692870473892,125838018406981975306222315634446064359222730508762622794286640312233770646431562084137125,38032207385335369303896724675760657646126637829266377157347536182226952356597500696188544433143209302562938402992,539375988949505290961272713552167210127824190101803416310272300123863269571494239853296511779142156478056649891887282,142243947263026729829415703542148905140,898207642081339008118764068702790724130378109668136114966335873337328983167665821276086200640879045228726,15543226261350871362543024752042414747715494920204122000492611938319621419142564296887,37731410423493519195583679187217299601508063238833064565293911142226648546739352873290405117530626712758437132473,21156333212607411156358662163154000289568705710888254070474871794670657834992920234896480506525236380806220738428264511551677,142239728511918393903667280957626136766,164841634725438930769290882655584008383,16020925481335931536636223927955834024950558139050383390661288624533275982323274748046715572992198,2495986956859019018728628861155,2495986961581385501598274074883,1263277701686071838134217205520157108353355,18824324472458768444223766885677389,10128652130040947504013605341637935317987485351455120556357040720725041914401007462676306860053085370523433296,4418377247255299931312536155127595379794621304317289526210588318409294175293459991661627911065369273185675491870119147860,111085502306703273873550976869644352054678721062975520580581720,20446689344920370923777937675958632,21156323113380397329552593504780425150526284826014469947590690785517180330919935833394330533867701439231927169876585988864370,72151834043555659389535481574898485617064499971500246057885672450281252078610699955955792641920243917045471754730,981076830109619403690776106559474077779994772481607773301674908774076161280369731093922996956334773090795,1955681867269222854152940899859121235124970728220335743333298221818602428210551765981836360173,1463468500980459049750774493226849570897703083001023347476952452462532874736068728053375678666304562684446402132701683645486666744556340606253567]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5276253190211543439735880090955268305979854851275134890605052376194460444563659937899241791364176439605575084614366776489347556703086176282444140338130858121470678972397427895127294301540336080030268283301527133946400877240446260056336298675005232737776006985560317621643472197592148449730086371572888401680773836025738839224972460580024454609397774492339944956708934396284282713298997391891989609779428225541761682896656938874565738832296358000875636342912099729299631868502543605517137535560007119616937577242002314594310235339906854728320265289205331645442390423547594659867295684718735628006164920698554153443648234352025728808203588066594872564393953757583131472155835621232606043542049319649679346299967722331591249500917570327466388079561806433650041611448334888530532525335714302502693468706143032703938255768063360489396049311974207024803656836412111951051328233313639301094330288662627333623483355971844685845277445520351671002982499155790440620062361829600922495403349481235904076078752586762594973872097453982133634463203980347964303362271949728128694373288994918369820351289088733966467509213306100896616444777358006466729990168597406235493892816232908093951878275910243034099882477720297834915476831937917159670614947344579720745560801276702967757547579187688876346654913383982359259362824783452617665478018511115389304574141316527340474568502948296398391314809733829588359668869955139605093894847223431022589489660052565076519107371997207399485058722237768034812560497261837796722059655824426523395106569052865383372753722989421105945967189869245417578347575811151130716486130749902586411572902876809366218493910592756728217546791229138794545305744469618762494074274680748433038653253861735742700952156004549314684850361307558934655839574451782219669631747906262421249390475016309722844861796222885012462572743547990083088862702488872593947819526549432737694991049245344214627322720886535893607208862751961759754464058248053494161663977285090649220054592111036031782457882777728202136706054717375657777459379486098510647872133441891170354467598727716268993799555756596023156022995489552670891944811783062252926048373681093276184362486751344369375472981466545974243908922201247564073385164962348743188505019038402421997928272263819683135273881499911780118795084911440953606534990079767140074725135428511280572109783414866344594813584157469185274141376118275260906351058161079264214020072093475434442780101347457135547316899412299774929491566624534715710457039075539827836137155825174733573225048783836516574021428722449296599294891741061243342246836831915838494640042580103551962414249184273806318148755872535752376895371555392589252916841471721772831636745792687679807740691402789879680655594988062878775003624858791064356008273290355428891269729832500569658861567787630997361538396940078062522204301266780389916214057406795927335558408362073225205179243773157881391545691851220423569829933823429772196360520854706816971201163507215008445406168549939701184085199796763221117886872230016186482309982819916941221862676106269711849651326912186031020362192071202011209491936277734300251365747464126699982379151338422752976130390674191679023902778115701450145525872136061841673450089111947106949854057995584540394159667521838500603509260878943330100332250718408707563643863275388969983630550598)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1075146109514767816506854915244854772345192730002108902601684219367120283359023863358675625921737293675397,30506001937267399695855024682089350,8807596929144977952824154858601821474511484181845430394906859984964010449306361127402648471110492012306086877,13462162264356356295491588559295170182942947560924542942179,72151852398265735848280489951399693758251363105044829477811619214714372476647466535435516473986513173754067139573,20908427125082250387546077924760422267667781920938486750954031082717816173674969239434253790581243822859195553377691323448317,32454083900935960995010528359758847]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 811737442137860155252167599845448290806365731195443504063465888980906578985292829061821161227449333988784981543246963983092725774858564757720726707855682658346021463798040052142123921223353026872909463592763730963282307047070369216013705586666069180700515620716998839837396697616311371785296363441243297466814644651180359286366138362186068137216003612390996608201051187473201827442355602527239791622013117556753643233360064146472422801341448404536983434984288809132830645049733816651301424512131919455755803584759065561225133955398203595953850541148721168976847159988712664735556076335093582711394628345159390002514439871180762025875698518822257707973461638506896139431261281716114779231634755736062151930235017759371102566421848662736958327875865008114791865339897442200425538097124696934142166349915986799065192498867856020908393605472152692297584662765418723175504541623062916859616451249356258433139352122644052368117775067799644317610402561369945496899400231038527524027742307598097331179415584796381436714925088738885951125331807340970635659719988388239868670828512432157490500735475181963602204535800429486627596588997748155321469439256007143753222920441624550917407632856413913749933412353570384547061288726880185126844857780669671949203836922558023166827153193696534057128956724769725814645634656402005893776983884949686280382021563436140500743017690357589974403650463555352262415180248258606469230958446367556084132133296799730776959731319059044040938115463692751676031802332459714386120352691016789556754131892171290252641329123103234230397670092383374547746056441121504604808014779520186846032352066773495503579926213512937746109916782381189478992189325374832491296778389252371957418085594635451274874295495519428150631899259106406596588532755868442946918569106635247361455111614270770910789386926476099629644287812259861970486462440819616929116243451576219589510826104559754832060883926398005389843633515430884403764665687309102361292082080307282220457062368455447120678256536917661627863605766672706945381857572469619946484729550001994908102410997442435046174282400901158518610098405606722036659561839139076004319047669222218968988474033872452020720797224192232027541294211923883218301896705390003983609862231409154915793037444227660858445260127550417386430753001790024783219795281954575757886357832898459447443602909386841907045831142044166983113373912845154606984378047437495745772509137437669854742833445198315547330148560455714737398063433965581465391632102569544884817402788268075151884513142728178410709673892881024613827124578025500386132111572557359694480911819729867704598149463491825058475311414914871202050087036157597502188796853832476460665146350074183806773568691335626790655153317884589709828149218021246301987099352444142397535220853706024220848213945443027937071356192565395822948237575362222950227517900458009316462995000)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4035074530224983919045165886408264499313750739589782504658845092475936898735765849093605013995273935290176207542833757232,620639019459924111832326488585687666167914243726160029082178895202203426924722270881747291808725326945026703871818869,4418377246503619520909384762131847226829610215990499286106561180613622912027733234537376699101772883560151923943939357814,317600057990391051265617410519289602249345714013717424678660848762,82973918249295441719133646270359206769519109065497325763652654523519327660040132525283909704707570837364941110553,4418377246503637875626843058614547751500694014166021613191782709458134551236987184094683907317936561144739612434991529242,238730393072003543075858089676421959063471274270744355998921854308206517101562959751560475,20446689382399580431318832434429212,124842764746382057623276647473656950027127813630654706075058795789572584102422151837105438,358909409412833514012374292399215131936,1536891404001574869660727926655322303999854115619662552234633115843887,730777912700812913074687116784263792992652641485518469966147039739107014097845210499511591286189617643408524700098901640393413098819101827271138761160899907,124842764746370297489213482547559243598962868765013358342241191669787326691546348159876595,18418458369084174988650424722406900,2079954052906029385148098387512313467354613,170156843362579415745898286431727009270,32453915531415669491225988673584631,265865153628366513721258765711646932473,265865153430296107435597939323194326523,11419293798740444204470905527726393793280753149,284474345371284930836914951662941388286,270821817014423909278989823]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4051719017069032847938403152403513912392336064451540129518829966176802859412072166827262824835752257037205067168350655441917450670435802920888086438006592660770119918946106398278418238619910200289286634176963338188738854301194717541706015204025738452147565456380494670208096040344068931503544326453679003481769290293020289790545364037186669148991526844069820692728909449824281973155768179371728946763006972642477884062359262664185109759242929705083848247700442605429444663771912531780718598198116987453792958145984412137430972252157435891712824901680260598907078997425800682581156908630616618919925215740701023016176231570644190475380378952506986311217815656707546227393555191811652883608297991885180262421263905718876348918992133752976475943464321636203533114556582264952860050715618062734510353160344486672896187033803863046108903245224957207527339026267616442792484197470893331533278464936642757945100673467095889748165197186406382525859131847942222462645846552147219835610492287760788814213947428839988315720279955952186708180120488092928497284490807082126405927156417253045721942001262799044943779334228717359774321400461713103816168022559737873598564580895253755767432697675849257391104979967731581715289058705425130117174461610425317390539272422367000465098378634885552060828426637237180571764057551264654499719919324351133498656419799416702408789516992176479292948568219099772730396738282396972558795603533322258220290970965810382087299121219828693733456209537644889639464100025790890133917258356801341981106107225601105240003951132585769872568082254029369141604023651783391427081233875259423841598074570779480316442253044494315685023407576592472217240269463277610580639469770080245033287469176970537579415873581462717768180558423905963305054583908408714591448553950776043186720927629617010987695794209311878437513053643954116811486605968748140117753129569646788485707270322763893035594836842189802188279637724223640538950830100833442409258266038099789466281255613594817059535090249176062709555050801254003503411154263586101649227495614860515381220219044609661989002419141447446705146483300546453543265820507610224528628527904613365972983942753414803562831989202712895972715871189285548799694623231420874516898779549447768084246165362417333399020161424933142871810929811412074355644245866734207174767650672617690370429041606189877420306297322112153825671637012662114127199214354754722801449280158769962856073336401550869276088061827292604919838158523425919675642453356983865192337136379268289267737850978676313577627665854119996202229850197659663439214079305333411707944722646611401670740759212400377605084694261719886831151217063013238787144889190614197879372228778035943139435653651728527919432670796371811532311305681492688365702188169603620914246157440840819441744622660086887121294792813051899576993282597273994500190377951894853321819583169648799624891168648090780745238404360644525610843485668413436875435732981)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20527928023621338855463690741497348,167494411335282802206633074913817673226,11419092351578740231073674937623216538053721615,36195638936167185248842833627488652156089292653454927899674165621628270738461364537407180338688194499425303640084019052396050,573443834179745261402486565540303398400695376134394677078061883945650031521196262461468297357810617925142,70000401249177129495815006502533462287531726503826225562102608995594245726990168281795663455003459099,284474345371284930836914940667825110562,265865153430296107435435792142007025187,32535451266155237099280307064815140,324943386102896369950457547328919973433939949937489229990567733712615091913338696496415261651035045629014151283600074210002714169,15239595305952190640009685723897375996771717747746395027074793934705555705689005997632,20446887452805866092187007966035522,218039862923578094647337484881133424767618380458928339078971341616931041459779,142243947253115953451115486177566408261,131516827916298879169149967419714558891780475570711302317322531994695516877453658294319601673036119622,591101042362861062645341774670926617799216474977361959957027746098859136517067293401249151054097727417849019791162951,329669314529122172579159477174830382665,10128652130040947475480181247302705519461837717909956547455446111276801739992722209552497446984655170420457034,4842299739487478001083215797859015106605695342000255558411061369174024886137328223264263147633015270461540870097467457100,492562808865354482305318101368196350013885588107961492624056351259284885711460787347656578294120394370376351478824525,3083579673897667822811589176695930459052539909563304007271605967209611887647814144065743800761596153959681411685507602713763117121106,17117867831444599767707855266373694787906626983637724418817140009486892628,15239595305951307054704448876171074111998859353996503889798525646907530410055174307417,329669314529129426134077164949878619738,1075146382687419644193767349792989241677519149853903264905802875756293921994127167711552470704241469046544,15239595305951307054704448876171074111998859353996503889798531691536628483201047838661,361878551668714809506747475398725273742846931952320633607650211699558202228680,24285258508452092934904093318700978341495446082211420890168664753620530386378114482125,4892628002029709322801402331087,2964509095270030839639273866546978557024136553085877098207084793457233832673034194,1629756110448376478731680620494555250878966137066128394524685064216741855510957224895751667669,562241828791627243860971136553683628342003315911601615115660558918244398222514689241790720766758189383648,74556741632634022996509459687893159041691765285855437357416527370881473822536053613636726189821392380582592364523,8378056120747673061323706553444703321176550091209289518664763308474984831283683354963071587172334,15543137289603972328926773551474372032368927589886903089883869194471035114251191074810,3066745994296636657766378906830406630845318001950890399236938341554153034872623183325768631678095101832698602590595670554057027731455]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 65404260800066356128903312657291525681271173016197441571815662612384292846646414849240435022847445737749862811407160905123370423645084718070992093838013433687965421481164581636783698305020668964379883212599371246158630171774844301711082330895527256247735737065852607707950521472711915629029911091668880191463850736087387523429582693047480603635986081719201708403558863846470614419417388692465600155587265394566025371791295145850078405099308933964087595061634951131553652946707263638725445054840281310287738588189646393000024765996226781074515561275957155982037650259151375846534805588551156786673608043975342273909725312536361508011498950484044721072104420110506998301058782035244695477326968176782046793879323134097927329271178603312925351263574229499778409794191094721953569977524102334904023803236940317289678285898866561729157406658699777277488041409607296059605647673981116499857062597306053653576295643687871527969350283810509439669447907839245749126479702271123026604816661019164982184241366229608902536229915945764676454584778657588774996313126560306444380710317198418094496950417457874156110984479540272517352899675944104522395858671283512947374502922798887449316763842733123036657810224314075156537816571213089200356648586164149091883239557753050489145307000085678833153462189111582323979008638486525238652611837012987494807750830457434578748317386401930219023570568129314425620745540300759762997155831255835947822716127583815459358761327380717393505599498135129837484846036521845734627164379188998021910029591249254762375756927682394009772749703881239062418162354243958228938662074581632719701855784605239583442233589806882161628221372561486988129971559323110168781169631619709856739508770630827419035041268587836902616671892398535401116267926697252684670256223990482045393155635038273385606898334429618245472165775113756664494632722025497905584979260393774792245279569279092307692454609090320933320309381954705031052462531309508635288921038838382950558330405336208434469067596111241522037297608343749309685866717575000903280373945292024179335326499010786233493426332569011706397685788384894815375870728107469815359300691949289806748959391228111407640058015677134651974290169719788943638392851289404998586230881744959225889709865738946811734957189521270962649074516958595366272160119469698944024922668829938389373317821701456449966540507840443068780267078380491279010564056972287598904251596679876681885473632905620221850027309760236669304130178152208472534710081016399923341437806901396596858620013381743656248692801077853424552305466937023443630390509581023409569391525941314138436467923217678422958032990665212339693158729558305368403812630799062766261177788737278723512895312319422169437075646744586712530865005724900104393598538311214238487245153706664266893862112196409258821574132130563340222575995708473541842954458935958704305575290123817861093194016663553226098710790871407251908772148463098943834167027024379849510939906780939162941483752417026212970753285756635262249624266636339585062940261706484964768147003294499355612083933177)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37731538890773534455150448043911097186034578737509080107862241621355806530769541897150764219147302666662148423687,1022711928802124655756401419825917453536770492735762727001733197400621297719958685969270554632,1022711928802124655756401419825917453536770492735851946323392172882605072526504102891305943049,1022711928802124655756401419825917453536770492735941149304186295375171215399594696337329864714,1022711928802124655756401419825917453316052220542479236015960082670598210158287236249516359692,1093064067452190253175557517735764674431431503110387259634436820813146281399331505462170287736032963182605,124842764746353107392138845193593439125494655827961141924639927562802412397955756253626382,124842764746353107392138845193593439152437804021408255422676091456437613090538331077459983,124842764746353107392138845193593439125494655827939359865229541906507117685256386718580752,12549946547964148858726508925165944591146209417201081870643360837780276255867191851751026129485844,92966533859398753791011301092930121943288069700542398019008479149644074611897492226473307257169887254,89685657772224235904452547752253689895257511889021020638219872427526310101149169102158987801256902680,102809162120922307450687561114959418090669747545711264511321323011600360151910875702446414240319389721,68633035741159466434203171775288839669796801865182133423270303006287782343181458870579515411073712155,68633035741175382234918179753480658225927131322966598312488272291238880536621018018191325779017711644,102809162120922307450687561114959418093960756660353674768620361241234393053282353207398346693466505245,842212656094595542636032500653747553039206491895290742228603043674345483973509795241054957411868560441374,2532112090637858462028210087121245440942010559973504944574992959617939596581252856075298974829148425398396655432072544289,173312599025509988043180576882172589954512027611998373754852114857703377194462314897644761421415187239814080528429102060387024941,14632444550129098470782440933044375162755318592945211546610356631852044425644223250481,7780109547267281158244529727818807494686668043002014894650937086049244786455742342870404733455003805062119480,109370580412842162416361353853690562232000047525650122918547073750750253035664124329153414234032848954,40990453522421347479108354000088908388705529979059619699878998700806681679627900553530015325271927887381252120948670118510652,224373789091484918509509446250446360663030808259481879386316948936382013259840,1392043343244261103857666818238803798852441645243918157150110453008408094912285522091215261860340270340370558209513698729253985697859,981127410616467639656750678799108198914037860902852671362973632380880819772961954790749304119622103056452,8544970855612442565417962119562958166407195224304951423528287930968321790488463870080045985939533,37731410423488597046948520715369874572144832972816174073049017376950500045284052505789209651758667162535300546642,21807385583275490625420168777873542155564976158466679566168882813403209294431529380250758696503229174172573755969777052366092783495266396,63734657429133985976464714770705065698190362024812089483985171472430817299446179805121911007540030365487429959784,11403619067856986962802004620584491158574014436735800123258429713795607254046503653597046687768296142575817154328326736979934787915595882,89685657772224235904452547752253689895257511815461234676657207226325652768210467243133238752149880940,1392048759772008912143965840349188689219351968343242174319132885697253101697799541428101658228384952233583524950241889977805874249917,124842764746353107392138866589974013409330627043165188465400184024156089458966374111101153,15543137320365000825255872175656794679263529869818976150847959086255146142557639557364,573443287033259044829716533268754675226127593431598074379880570140963887757858376617935060524025396707574,15543137324888460621892876536095627207983725269476725343585072888007649264135221821689,1897355631142116060111377530585745027782300344056780046877650570571129402086146300,1022715908238185548840867563683601516900783241572401317884415319761175397899393994493268181308,20743142959058267254114645086977630636696884284043237231632122043209446318052757706586235298227229370276362167664153620234578,74707140120277463770803850327174993040667753957126180204844638213654250844052684319034957233262568959629016023392,169927165923409891531871878097660057269202398918278419195864205628555406863050546647886966259777540102225982025044922376076247451,235900885654480286933499224209978929469539581127837991280347247211248475420211710764397837438898492331179967192239672346918899191741299117502112377623889752798055743999]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 90812645583372661204039025869408544662765850768534647909043767339522949907738218499223706028536906856588023481749179425687430568295469409147192259885301229380877630374361786960315926088777062891892613637775592969620497879022244631213963909166407389773188997673530512382329748544803259000988669372552239292279075305157032441120716811347395021516208325701087694823503758018098761776917242376630228162028484643945096396639114158094668202822297668627092797484249209474336811474822593777809688193270041407374041047346383335420207507299867624482955756246552375565169657738401865798379770367227742794942616678995020477346658897751626028920590580112089517911676477275547312844462734024752956419577847902580966649960099967697418380018970661284103476363410913315284788139610012329423629028211396960223399502786478309430218897647100323034104277967058472954507264587043826224184020805410449981209347482740658989671557437461795046852357370869417839534902599234308617798951258188396850626127506102877266000841694414059664647894604279074476903716150769572577618152241264769638705292144808661893881957585594554780646848469549771328629958113692682865677825306927177256279001091472001500553628589887732273597746284081279236052375195999192928466312320812653760441516850372549470366122398460416090685205062614661065726943820765629650341023467640288085298234553560809414276430515329835070026722935277544977627013256920306243346771830009932741091082185347615634767519739865039182717853678812957015508389820056288272502821975692328931744976246931690254830083090899374441854310993920503045130356235766270388469786454853958223622508585933328182526518188840583859309247442324470617328620719727676946354511099551249738640520274301094367201833878639246696898513871759742262702527989334831876068661827821554360163475932582244645192442568497792502265793615668566531480110243640910999892626872947974847626202929957946408326319501849012652915556893564212041009972794434406050541096404936751640244453223515876564713459464781700715577194191532400446663195678690693281746036835414844649679757800740678496730825957526164183822734398722912025183041768017763494714666062667888599168703177888852777621432616370435659177097668778773896175759921881971517962494908402036164167080770784241632752434465017170129783773052231907042242548814647184101764780088843272435135799552085364437075457298564796303407340866411201332012731818861675257984928334342896100915431925778967095675508551021213423418837377599830252147995833651670675448674603844269435532993876407318048627834079168015654922421813312015754405780026693892584536629674161861493642935075262876203273182326893019796461659144466549483600225841573355613828512278001242666987798825658754850553029590358418693980280111105235015303893842187801419790887884705540629201794400706631289236225253085552700975916777375814554472654680762575901045572642184448291087618406928611162581499080922972611077178749240311813029263375891914875173)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [15239595305951307054704451488033898269813093799183930726037001126681120262814387258163,15239595305952632351775880319979771821146903477375351898049012839445086107239329153998,12388561709456473659744688967552404613340339642459057591907650762798591675709076694940411560062866169986287140514921104886180069391985077907240371199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 419119394332817627533110472011981267329008709061854633991328528922552028158613302918275970804080824356118517110037947522326512884129844026695406706357218793362000475042141013767709842923869864241576172677270938954143472704526308382500498334054542380872085616851878766313835089879330753976622735570272569004098228166976217961281224634949374287400930247241439229492957606534147860041218024120959194571276278410016279988690567143197022511172149386868492107718461897872979050793834012231523325548118522593488883820136814407003791103864194534165046708236731464194632245931411800282679136910480187634218064254609178485548644634818203407977292056947400609218029496255967885814698264291637009190407361250941845926496577408909113277085718515152666084839226609957276862217688280595292452326134758716283707849277629205337619632015809226522951635247215313285098784639403135481854460417110015601072817986102762824558248252043788678012991922846662545782059214813746559664407373658238320555328832464179248401729746039155197486803988719783492756851763350999167392762432136386395731095657124918589266199284799581244253196720294144193470533021666502635520231068562628068001665995055779567710053140696593580039381176101439854535953783168062256591261923971988564739081286409326685683294734996712307519379481641550858175723610421788244885342886766826878864400094645484686475012569512506378813542253260823249585357121126118519270988281207144551445771714946359899825954036666597054262212267250958690273452557842916280057908501493473438158461649335283413777006478081892039111551591581262025979168087437784875484025648513188756174851447605872677510428998050964543305760429179635608978765369701506621791481184840437128510838031412994329220831150547769372826699881040537684528354532786379891984076688984734620276946095334358884976058012060743607400781607271453899772996775491536041670089186479676217017400235969605760267443702367241228846944713236124480702416484321411416346016459397332327543294108106991411911134626281448078238893504660275185534290433209225741157841768054370652468595600408548490732555432573498399727559068526046425361730226074820380273756693714988970373978783757977972230102044030810647214825142165584274464933130356471544903107824968218230980062019912030375326179596303893140190939874744523640495711641811305506704461753210451238497382212337208719676268960743716206988588782924831182495876619448271551185616533276341535345445768080811526438865904238648165759398912706356117761028399684781787476485656928676979352120559326446923227649264513280521867787925686932167899468734940377596050853042589829633199102062086663241930812629853165374865695555504720891467559765311805661965813830445554611614181317261716831896983766340420663107292908092177815059886658299764420)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1860302161371009161951226669454476820312360760985901353735171292411143956220462245]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 166 s26 17408 (Replay.Compact.unpack 166 17408 59847697921113505432767285240415822188524839593586450836169609528216004905879625113730390880430253978284524477668740571935139962730781167836618846584116637360224043818881714271024917998880163878620798036180047585602679608838303812359932012500345386254864170912536840725964333539504830078297909073256321814341561959647987137240200544144444710478365375219424546050013333873980511431084667105890685436919740101670549654616149046491589523041850502594581456337265315432102753711246523885344764769623206409924988269272719480651675910462929725533693725293699883347738449248710745788197440504701504257944405429116735888550671388374209831304485463606990791239772317311649111218738585643004499693232153619962460224378558217770207701621323917485160360782514082784354986220778578038539526822533654008082447148617513602474914239335919904919575869823536836645596360366980865612)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698475261225408158668381281902647877511285560855688849383098006175752 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17573
  rw [show get s27 17573 = 3622036698475261225408158668381281902647877511285560855688849383098006175752 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698475261225408158668381281902647877511285560855688849383098006175752)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b96 : f 96 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698475261225408158668381281902647877511285560855688849383098006175752 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698475261225408158668381281902647877511285560855688849383098006175752 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=79 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=193 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b65,b77,b86,b90,b96,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b86 : total t p u 86 = true := by
    have eq : total t p u 86 = true ↔ (∃ i, q i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 21 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 21 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b90 : total t p u 90 = true := by
    have eq : total t p u 90 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b65 b77 b86 b90 b96 b113 b120 b125
