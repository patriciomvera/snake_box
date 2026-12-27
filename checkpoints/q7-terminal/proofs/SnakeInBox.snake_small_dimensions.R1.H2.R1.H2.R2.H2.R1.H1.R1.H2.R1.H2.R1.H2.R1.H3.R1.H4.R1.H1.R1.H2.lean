import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 31338833059849))) (.fork (leaf 43433863553039) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 48933971894293))) (.fork (leaf 47832447000599) (.fork (leaf 48934106112023) (leaf 48929945346057)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 35736342700049) (.fork (leaf 29140078370853) (leaf 30239724216359)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34637770711055) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 30239992635415))) (.fork (leaf 34638307581975) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4399639) (.fork (leaf 62129856716879) (leaf 62127843434513)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4342097) (leaf 64327135158293))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 48934106603545) (leaf 4366867))) (.fork (leaf 68727060930605) (.fork (leaf 62129856700463) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 68727329169461) (leaf 4301323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70926889525313)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 110510650499207))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4505999) (leaf 4538767)))) (.fork (.fork (leaf 4571535) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 1000319631452557349114944307220))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4571541))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 122608365592731))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938193) (leaf 123708011454621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125906229502117) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4571559))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 103915460059181) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 131404458746027) (leaf 105015105871919))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4571573))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4571575) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 138001260109979)))) (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 140200686117047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4522433))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4473287))) (.fork (leaf 4587975) (.fork (leaf 128106595147973) (leaf 128107668906181)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 122609439694991) (leaf 122609439662223))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759)))) (.fork (.fork (leaf 4506063) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440533)) (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4538839) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890863261) (leaf 123710025195735))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 141304358772959) (leaf 123710025212065))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643239) (leaf 135805190037703)) (.fork (leaf 127008828350631) (leaf 132506789404873))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 1208304440598833875863278518376) (leaf 4424169))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4588009) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 140203907735787) (leaf 140203907735759))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4588021))) (.fork (leaf 140204444672243) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310421687))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889951)))) (.fork (.fork (leaf 140204310388959) (.fork (leaf 140204310257855) (leaf 140203773386943))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 4489727) (leaf 4522495))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588031) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 99517815234611)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12886040640) (leaf 13422911560))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 9663832080) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 1335315) (leaf 11274616851))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 1597459) (leaf 13422362643))) (.fork (.fork (leaf 13690830867) (leaf 13825064979)) (.fork (leaf 14227767315) (leaf 14362001427))))) :=
  ⟨⟨⟨(jointC h 8 0 11 0 (by decide)),⟨(jointC h 8 0 16 1 (by decide)),(jointC h 8 0 19 0 (by decide))⟩⟩,⟨(jointC h 8 0 22 0 (by decide)),⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 31 0 (by decide)),⟨(jointC h 8 0 32 1 (by decide)),(jointC h 8 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩,⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16643981331) (leaf 136349643374616))) (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 13423108168) (leaf 14228414548))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 95668786282536) (leaf 98967321215016))))) :=
  ⟨⟨⟨(jointC h 8 0 55 0 (by decide)),⟨(jointC h 8 0 59 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 13087653934))))) :=
  ⟨⟨⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩,⟨(jointC h 19 0 35 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 105565330604086) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 13087801408)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 13423370312)) (.fork (leaf 16107724912) (leaf 16644595832))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 136352864600136))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 136355548954736))) (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 3285131) (leaf 3481739))))) :=
  ⟨⟨⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (.fork (leaf 3793035) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4186251)))) (.fork (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23019520016) (leaf 24764350480))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569656848) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236435)))) (.fork (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2531347))) (.fork (.fork (leaf 2547731) (leaf 2629651)) (.fork (leaf 2793491) (leaf 2809875))))) :=
  ⟨⟨⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 11 0 (by decide)),⟨(endpointC h 8 0 19 0 (by decide)),(endpointC h 8 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 26 0 (by decide)),(endpointC h 8 0 31 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022867) (.fork (leaf 3285011) (leaf 3481619))) (.fork (leaf 3678227) (.fork (leaf 3743763) (leaf 3776531)))) (.fork (.fork (leaf 3858451) (.fork (leaf 3940371) (leaf 4136979))) (.fork (.fork (leaf 4186131) (leaf 2433187)) (.fork (leaf 2531491) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 8 0 55 0 (by decide)),⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 19 1 (by decide))⟩⟩,⟨(endpointC h 8 0 31 1 (by decide)),⟨(endpointC h 8 0 35 1 (by decide)),(endpointC h 8 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 42 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 62 1 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481763) (.fork (leaf 3596451) (leaf 3678371))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 18858967080)))) (.fork (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640))) (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 26912030760))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29327949864) (.fork (leaf 30133256232) (leaf 30670127144))) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 20738064430))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30670176302) (leaf 32280789038))))) :=
  ⟨⟨⟨(endpointC h 19 0 25 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18859065396))) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 25569951796)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (leaf 19932823606))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 62 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 29328064566)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 31072895030))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 34294120502))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 26912227392) (leaf 30670323776)) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 2433219) (leaf 3481795))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3940547))))) :=
  ⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (leaf 19932971080) (.fork (leaf 24764809288) (leaf 30133518408)))) (.fork (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 21543632974))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 19933069396))))) :=
  ⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543682132) (.fork (leaf 25570213972) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 20738392150) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 25 0 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576))) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))) (.fork (.fork (leaf 34294595696) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))))) :=
  ⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 62 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 24765202552))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 29328605304)))) (.fork (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584))) (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34294661240))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩,⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 18143619719177) (leaf 31338833059849))) (.fork (leaf 43433863553039) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 46732801155093) (leaf 48933971894293))) (.fork (leaf 47832447000599) (.fork (leaf 48934106112023) (leaf 48929945346057)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 35736342700049) (.fork (leaf 29140078370853) (leaf 30239724216359)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4374837) (leaf 30239992635415))) (.fork (leaf 34638307581975) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835412069279418597398)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 31339772715033) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4399639) (.fork (leaf 62129856716879) (leaf 62127843434513)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 4342097) (leaf 64327135158293))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))))) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 48934106603545) (leaf 4366867))) (.fork (leaf 68727060930605) (.fork (leaf 62129856700463) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 68727329169461) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 940910596906454227163330347068) (leaf 4268551))) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70926889525313)))) (.fork (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4505999) (leaf 4538767)))) (.fork (.fork (leaf 4571535) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 1000319631452557349114944307220))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4571541))))) (.fork (.fork (.fork (leaf 120409073868827) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 122608365592731))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938193) (leaf 123708011454621))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125906229502117) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4571559))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 103915460059181) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 131404458746027) (leaf 105015105871919))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4571567) (leaf 97318524526761))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4424117) (leaf 4571573))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (.fork (leaf 4571575) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 138001260109979)))) (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4522433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 114912724066501) (leaf 118211393167559)) (.fork (leaf 113812943986823) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4473287))) (.fork (leaf 4587975) (.fork (leaf 128106595147973) (leaf 128107668906181)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 122609439694991) (leaf 122609439662223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759)))) (.fork (.fork (leaf 4506063) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 123709085573321) (leaf 132506252353743)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 4440533)) (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 4538839) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 122610245001371) (leaf 138003407790235))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890863261) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 141304358772959) (leaf 123710025212065))) (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643239) (leaf 135805190037703)) (.fork (leaf 127008828350631) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 1208304440598833875863278518376) (leaf 4424169))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4588009) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 140203907735787) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263))) (.fork (leaf 140203773452495) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 1238016210762704572061983604852)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4588021))) (.fork (leaf 140204444672243) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310421687))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 140204578857083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889951)))) (.fork (.fork (leaf 140204310388959) (.fork (leaf 140204310257855) (leaf 140203773386943))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 4489727) (leaf 4522495))))) (.fork (.fork (.fork (leaf 4588031) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1122313) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2089087))) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 99517815234611)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 12886040640) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 9663832080) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 1335315) (leaf 11274616851))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 1597459) (leaf 13422362643))) (.fork (.fork (leaf 13690830867) (leaf 13825064979)) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16643981331) (leaf 136349643374616))) (.fork (.fork (leaf 11275624488) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 12886237248) (.fork (leaf 13423108168) (leaf 14228414548))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 95668786282536) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 105565330604086) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 13087801408)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 13423370312)) (.fork (leaf 16107724912) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 131954818023496) (leaf 136352864600136))) (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 136355548954736))) (.fork (.fork (leaf 2433163) (leaf 2629771)) (.fork (leaf 3285131) (leaf 3481739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678347) (.fork (leaf 3793035) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4186251)))) (.fork (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23019520016) (leaf 24764350480))))) (.fork (.fork (.fork (leaf 25569656848) (.fork (leaf 30133059600) (leaf 30669930512))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (leaf 2236435)))) (.fork (.fork (leaf 2301971) (.fork (leaf 2433043) (leaf 2531347))) (.fork (.fork (leaf 2547731) (leaf 2629651)) (.fork (leaf 2793491) (leaf 2809875)))))) (.fork (.fork (.fork (.fork (leaf 3022867) (.fork (leaf 3285011) (leaf 3481619))) (.fork (leaf 3678227) (.fork (leaf 3743763) (leaf 3776531)))) (.fork (.fork (leaf 3858451) (.fork (leaf 3940371) (leaf 4136979))) (.fork (.fork (leaf 4186131) (leaf 2433187)) (.fork (leaf 2531491) (leaf 2629795))))) (.fork (.fork (.fork (leaf 3481763) (.fork (leaf 3596451) (leaf 3678371))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 18858967080)))) (.fork (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640))) (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 26912030760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29327949864) (.fork (leaf 30133256232) (leaf 30670127144))) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (.fork (leaf 34294005800) (leaf 20738064430))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30670176302) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18859065396))) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 25569951796)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 33891450932) (leaf 34294104116)) (.fork (leaf 18322210870) (leaf 19932823606)))))) (.fork (.fork (.fork (.fork (leaf 20335476790) (.fork (leaf 20738129974) (leaf 25569968182))) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 29328064566)))) (.fork (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 31072895030))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (leaf 34294120502))))) (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 20738211904))) (.fork (.fork (leaf 26912227392) (leaf 30670323776)) (.fork (leaf 32280936512) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 2433219) (leaf 3481795))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3940547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (leaf 19932971080) (.fork (leaf 24764809288) (leaf 30133518408)))) (.fork (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 21543632974))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (.fork (leaf 25570213972) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 19933085782)))) (.fork (.fork (leaf 20738392150) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536)))))) (.fork (.fork (.fork (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576))) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30670717040)))) (.fork (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))) (.fork (.fork (leaf 34294595696) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))))) (.fork (.fork (.fork (leaf 20738670712) (.fork (leaf 21543977080) (leaf 24765202552))) (.fork (.fork (leaf 26912686200) (leaf 28523298936)) (.fork (leaf 28791734392) (leaf 29328605304)))) (.fork (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 30670782584))) (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34294661240)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,29856974738307892275596510602104837,305741587804228498985678562294759821321,43974660955555465882030788471492618,204715715923834479875035254791665913869,38944762041267400733681391961640976,180786690887057399296261375476134842386,4536095224758256227553485590547,22717804196366732980586534314741784,334986226591506927531424742891830644761,186104251986542214742670987781759832097,196739373710084838569004015051107209250,4753999269073820604872522731555,22717804196366732980586532435136549,3169205089899514502266808700966,281811994949073091083036218040371122215,145237708840,110339657770,297766625527204496884829708158133866540,281815159004971260743622292214492958766,319035490701483669729178003869753413679,24989711405599679413259709092335665,147387617330,149531234355,139865002036,149533528117,20122051957483014270628282619662391,272040336582231908244262968,146312695867,3644632100508856551023087980606,281709381577642519368962111,34388352219162156208194,40648345780556591932503439260586052,39674790119581311752153971198857286,3169281252668872079474821173320,25962752021863400093065534578921547,25962752094399687139706233443356748,1644360053834124851057981014944967000494158,196739374185455023761037313553412001872,24016036828635119678110564402597970,265862232723678548598829126245079846996,281815159004983351034998308820271501400,3169205088866370713557492830298,334986226650931677965757552016664301659,40242836255903469238386607994998877,4199373111202938668743448072288,1782706200384914396352170004579,32778473683437399215798461236088932,33265310942300775141890164678824037,32778473654422589195156423413698662,31317961906845500442008207579779175,37808808416700183469757949964554344,36750111991696548532446,186104251986515615127724256599308767461,12332348817410587566824342495006955,329669314529127012267078777397937967358,297767842154862020708585894520412967228,3437806271727107521425293763438765550266424882172942714649255826526674,5934523216631897545218722287661325828012691576040091914708,312389269503778111859021455581239775702,329669314667782341886507307093751009753,32454242362093741088905258800255452,14605048363887233698891799113863647,127330230831241810536426227324502390518628898391194359989513451806422970478165693038694911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 467736247025665841596937490200705435483584907537910278762641543687130246678830337693329723685423765030526354036222877109382966176516779604791175679278217279030581581049349691526263764674422132405197263400619763143994745940729301325709406323927235800196553200924049308852485572705341722726585475225338450596603130356292617071974637207508744908226110684514501014460179086421354762439894155347079167245629990421589223418790824551674428386226637471383341764931816120370735414109040961054292576982966088947459118628803856949809342549312130594892962650192800684816011094714666001083091804079880554253701753250448613594064310887277505288926931027827042460662884965982464081357227924997613651536654452763031413248563433565679217094441061593094460426698262235024298199077956422163736601107739307800794335907140432639553538290219795195119707851430498161917812669262235941781522087552583995623617991618843410008958715952431646079772368075584427860990184470331961767164247861522460127421301399807467758462989786494855480032051063268805730204921097440238288658055043626846015965610817013752085599042192900900295618956390817310559614652990511329020295230138890285749894381989951378651812337360580661867859170376120838612793911752642702634342743954439671234326496458550417813626996717544826232748454405815039983090669576210874579717726446699888166314376877751365365962798314959566399603242311173391381376901741265310437735073595712946568115867282289991405866373396499455715775086418249660544381832909300392227366833142996537380891062396562075514766267364191452022419422436757040614992535155575089398733617322089183382290821812799264226460534511345342605412533095218780843724598090045943408963273370226232545036149683509553319772619511002630945743921937173446670701270873334772692241506578329778559848780829253982346771013439372041164993067540867874360653964477837517626403464941579530871099930928641639282396470987426620994561592884621955889652978449639587849829180309157726878068341121605064383721427182982020419419772514282284347671934027331931725068406461700371250205722319217807215329217857278837952591984823848158192853595260389894273986087739297081249347075545994475761405194694770288330789684676697038248031042649973616614469663178768827812950883925170136765886406005405234208493096165642540256292837861795183007607837911059349862019497266171940006360673239628190653177289636936337980757158510742762682768650190289426277697226525672962387981048260006393024030456087113034211103993896660733256947937784743430582090557491656518083548516153739335654996540061106021295286845230974762971881406183690783858090124802816725948633734555020441087617162377717043357555832265913721256523579052997339486925166716689654771955606448344474403140339136781548141540748124404802970520525613005632074476345082459727845997116433782722718828081653839140690667458101402862095477814123388240533114039728755864523282140848436680052288723811290576822190899814624888529693149804575035176286666427317251329610624862950725125889885850237029921588885557613361737753749583209289365959486404574055694634602891657603705540514301227573553531866847642250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [38944752137747086612768778280243717,148459852294,36348465030176330186136438178845192,40891863459700451058728490971697678,119644556196975098793698163201740476976,3437806271727426286503105032892285827614850944721092894625029851025970,419654085683508571976798059503669213425612421183186049471147512373,4001278522268382470111868064313,45191130075743243011988127459414593,44542568424457712653901311507501636,40242836246231324181125711494943302,4912454387537965143628763894345,291121621541477460303176515840265359951,200734117808355358642840545602935657050,1481004570367263352856031381048371540398688,44217812128272677170821680373273191,44461201043516497215909047388705388,44785719597174923942692203409281645,45434994447018386152554990564086385,138791064178,145237971571,145238626932,145238758005,43893055861109536104855503377109622,43893293574614250444038524352696951,146313745016,44218049870799285927118155486925433,140938351226,142012093051,142014452348,143085310589,143087145598,144159969919,147385979520,147384996481,147386045058,147384341124,147385455237,147387093638,148457951879,148461097608,148458738313,148459786890,148459983500,148457886349,44866611522084816285204971438838414,149531693711,149533987472,45191367789247957351171148435002002,150606156435,150607008404,150606615189,150605435542,150606221975,150606418584,150605370009,150605566618,150606680731,45515648629401669738771283479990940,45515886342906384077954304455578269,44542112777886345611356556604084894,44867027501375695995801217406472863,164843419934070030979772996301038031520,45435014256477161523720047385776801,1505413674000315851896185262754,34401264526974030852492955592594083,40242836246231619887554211526120100,4001278525810229396459773072037,37159692081219635016118158491751078,309729758638744421959111174731772564135,32291636424574613711617968346075817,3169281252668908119266956415658,4437086614293784211702045217452,4952064843050818288247934423726,3763492480381300689683561190063,3327698894432680633322242052785,4753961791930654664802058638002,4753999269073784576075503768243,4912455596463784758257938600628,4952064842608042356492755145399,2931567749578026538715247284920,2931509719957967308410813944505,5051104882929962842485103203002,4575714142308998702820923478716,4753999269073820613670764810941,4753999269073820613668615754431,4199373111202938668743985861312,4833217762395335503453114077891,4833208089955706870690890388164,4437086614293820249297305211590,4437086614293820249295157203655,4496476307207549781085215986381,34400878289681773813847194585010894,24014927634359034497631122274652879,4753998063689829875798022034129,40242836263157023597555461481075410,37321971173552990736608852999279316,40242836246231324739633639013782229,34401264525766285732600836907078359,38944762048520955777487549300511448,40891863459700451058748290502496985,244597423605431251003163463579737821914,36348613619248818930118715507741403,359572481838628352907392330193072394981,2945613117382595095982446744348872646693606,108679582387246384565439311781967595399858722047480149096108777,305740289611161948329642283204863234795,6155202574516585540812355049533258839207030161288077087470,364229161388837306068347403376888746736,305740289611161949215212099532488086258,38944762012251852933385782236812020,36348613544293942248382821322199798,38944762012252443301271329315492599,364889393821759551409513062005471810298,38944762048520955687397962955100923,36348613544293942338457013966607101,36348613619248818930129712503493378,110356576607101797108096338201424233487612941472515,372864761796469046646935904367153877765,25962752094399687139712835882324743,41378641290187205579067107781088010,3763633938869511260075741549324,829430722490879618731146630074117024735892011835123750618359796495,41378641290188386404914592797889297,10125621908139062083067630774861919879709692693,38944762048524497642419495325668119,41378651200962698327502338215842586,334986226650931676194744017943636218652,36997412994932088985341109347816226,32453885830526723783090145503744804,366885183194205914126007423695959200552,10259508055075054223774977960131115539600347946,369546073282943220349425811689477051181,30830530399282434370021246505751342,334986145461851586930250754379193520944,265862476172013705378482625205320028977,36348613619248819002193903611188019,34401264547527393225536329593557812,36348613619248819020208301852234549,36348613619248819020188510105637686,11240909647793338245559957897831933917141209912,25962722369331634437194090674426684,40891873363221060705815666282468158,305741587804222453913786439643521487679,2931567749430452586125570872129,168821191800840131848027118312841203506587338117956,334986226650931676047007904981048890182,32778473660467661069167947305030471,41378641290187205579067108586394442,38944762048520955777467757552997196,16414829489969283978913743081716961676645405518,36348613544294680244259755021210447,134470283546630348015702813886870229444198434116435,297767842768954025997386648549674226520,4912455596463820727671933408095,36348613611995263976402144514282337,113561277284,40242836246230734317731287641002854,40242836263157024156074383580238695,88431287059663199562113333663126607758584455467880,652583508372738039732870895018889753183289364921815914,138253991962742876746046859520825103212,85507971509219776392542182685097958881253405594477,19148843016445345784024781799428976,3054519426182400787348346178359408170996593,4575734691981878789866722366323,10794867515916378994874088363897275330103153524,34238985495088146722386423364817781,1742442458415038590909604812374814252602231,4437085413632196007489959269240,186104251986539796595883853344057594746,13462710013611808217151497037671869543427146709141792854908,200727545634048443732645679314963469182,303083537579696611560004540344373089154,157129178440825475785569305188822543174088672088964,22717804196362452921557696723030919,24014917728420868575359661779751818,904041075565377901303083763644125965554756691874288525,22717804197571378741176723944248206,36348613544293647100473243922862992,281815159054502161532197105640876184465,24016086405474498940258565040116627,29856974738307892383735682780533654,34401432907372293315395946845311897,3644650234838872628229469377435,29856974723800044570455812294874012,4437085412451604391172205089693,40242836263157024156133766066607008,22717804197567836786166188569007009,85175122178402979966277920959755659419814730821667806757032867,24989711416483701102559725712348069,34401264547527393225527532158751654,1524566032273753859441949344028638220686253,40242836263157023633650230003930030,289791906767859638938543304787067802544,24014897915335315691232747059418034,4437085413632196022885269640115,13732644744761057487684877235055609299272695569891447608247,37321971167507476194809173950993337,305741993452420571576293064305409397695,281815159004973679185611375051235824577,289791500574969112473224703885473125315,763346334567017546442542152883858875442926348600447940,212686865157322237048653658938628543429,610537204314592907639755721,11419337386788614214228180695774776784344159182,4912455596463262281318677255119,4209230689088692711951000245201,25962752021862366931282220647486419,24015403000915973224453653729416148,196739779833645886687998519554443842518,22717804196366732980586534314546135,2931567749135250637747737105368,40242836246231324739686423089124314,40242836255903469238423998906766299,22068687851210498055109441380160476,1137511577891686624730932940520992638815472457087587293,59463573672597853981112356173369148333886686391015804340802526,38944762012252443193167342312887263,4912455596463820795849171538913,36348613544294975410161736666747875,9188963373917519526957767732428900237021123556,41378651200961074599653096927499237,204715716191277889673106604438822949862,34400957517844730800042557158233063,334985658654310538347041256861419181032,108675438576191374985386083757440930939843231081755390226568170,116933333969600480352173641170382078465030152786923,40242836263157024156111775565616108,3644646608061341673967591003117,40242826342710420034693485685019631,265862475835275876673440246468148990961,319035490701512684686790588708388574195,204715715923834481203200828098753631220,38944771952041270060529748760597493,4753998060147964961446329062390,4753998063689829862592607720441,412547088038722918012479650507114073839945015137542198429142485370081534120959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 719692034880202590498065220573305777314534500708900306262029807590680511448338228309156219970874393316764395692783539789705663876759897557410532716714271483735347284525734295098862580086798162714417433433455654248721400897889273910490402381964748026299149333200336081768793219201954667547835726931071293759612178302076654825013656206616614916399923625202739338586425700043282897748090844280627817647433651796920030755221406896558305505260585909246176525516988891004955351379628901056567048779860733584951812281744233072212271253224437031606398049723697192830065888307638605824455913007232193729706495915345464672579672728633207761022432361138891377203611829694607991841752995338599162249775849002085093278142503916674713261719499949699844236094853535534706541650420718084773395206592256886047867990598430779540826446232202121848189106652889898104240896970805807311709704496828236281911392096959420240024294605170678513833838376120296019468801642112749090093125310837227827474345380872579002441201621642802427143154865519810908194608593236850862025856722983120003703384099806701329187909654026963127249931537180416065211013125852165609095335031198293970515686598477611424267173714497693812063177664967352441851432840592301958248330320898668529584019188121936183632290144809686397652444398751667232109871275649445497525161023064395647772675969278291991028066375426701976203028638311110120467124544686397970509345049379133031823847743441332499726147383568431934254419574820367853199086251029219427655201532162645881222556991531147086207333921407828469040319821270736362337142778122668377287709197950079103103294271068798172952869362624349760979642485371473215432837091892840632557520227408157481918959630858619108588434606486997294053376403237157344519344203057796480334100889872995699596437697216597725254365069124628046906590596261543231818045018666531295012934341367055659549137836264045378946221398407911612790734053535499870609029616600386902804070849930669082166090845976757680222516645201269485312524133893898321443297761040869083554335363790788390785295216961529330624781248565657110697747878326310518474776503098008304834397543000281567632172482175286781095515009505721153940641126650516524960558666129965612974681916530374666976500167876400237963058670957872865111505514538395748496594206064932120453791847921960579892303703256949724137293090751691110745389618679700245307217733207712667594480429174769273491953461693010867548905324509019292456677155105412096493113495257074408353376381513855899278270494377876834247076407837582950275699368659672892944680368921173941764538354095598707854219991267425739271542117826829422380583137266668974929055490663398383960604531658449467330236440143347016813551898970181330963688678231305014091606672049990198086685401936049227737676320864168149591226946084864525075211130300812165111000796391802890225023120005197273745741017687227543344552007444172474607276149548699804669404596016246093097492380133663053304620804983502721776391273594386758350509172464793589798749508116345334985442254290604858451672525106834968211497935586684636477721017247589285202198759529618808034268587974944707486086382395939767719101077606928114715233746011131454141378536369153480529097696039250060188668496663100652050457755577186881825316481804361346010702958381810486225535253893523574448872962056629114485253625963137920861893151211371577059279945799103641827128041180712428313103091216970618096842556162124209051538706743673671450675637106415381691366326710771659538263248732637794908783421442394629364626086427373835293276690442381206741733185252275001330499539875301437200707627977205799028690925841907612759332615881042321963347042614055999587203752484239240726171017752082309396658151703233906106044398885087858837761031237785769354907677589071330531624044026604879622437695583689748649218534707018787711489761656783827775162232474871410401670480531658082081977388593664144056806043476941566081556684839352619975706413317897381143190159484816357489306403751217721913769318281119989899918269269967749979054867434862298342155467809357626864217103084219954116953684)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [412547088038747603794764614934526590950682229782105021904814523084333772280832,34401264547527393171484336630305793,334986145461851586929980538401551291394,25962128094038380849515685307487237,25962128094038233131441306458690567,204715716399240931513455381269547979785,366884615009421516494486259503613973518,362235319068386079456444204658819961876,37159692092101738334143883918808087,37808808427581106196180563319690264,4199373111055454801342875603994,4437086614293694133112160031771,4437086614293658086721343984668,3644646608061449813135206028317,22717804158882210558498054978409502,22717804196366732980586530824524831,29856974723800044120025480812860448,36348613619248818930112118437975073,5546266388730122256313482351650,36348613544293942230364024766207011,4753998063689829893392087127077,40891863459698680045194426265113638,5051103673118555368540612793384,36348603708474949819458535864701993,10437984803371554735417746909729934941390214186,25962752094399687139728229582410795,4912447133983047440458673820716,4437085410090421160731156124717,10259578839124853719101545651851771107510686767,38944752137747086576750978258146353,16414829489969284127477428128339126327112668210,79661072799406498990828966677110565560937590920243,13471261792859105785240637401434445707944924213,13266550584380662178397688712712924400904820987909940810806,1643327064997196478836894500729042973174178612033197112,62721344070318981485626,150883524122283533243702548859871401019,751366040181198361233567988748171905341772066311476284,204621648596380969407063619046824943100202048361533,37159692092102476203906832300872766,27586176845448406481615040281187394,36348613582981044467807019990553669,1252389994361004062564640208081472282793032,169496691999937331695806871988367791178,108679582387248942639363106292808206479808244286160801813337166,24015878431547456274514607858029647,40242836246231324613532849448195154,35569376273392911094867,303084186547469613035870263197219165271,329669233399483757381875726233933288538,31436873228929464898651,359572319579343058409386526011871040604,25532906195880575079517,319035490642062546810317863971134739550,33207904797183890265183,33208120996354283115616,33208120860014841271393,33208120983160143582306,35569592367010187678819,33207904783989750731878,32322425044052719801450,34979152441463406171247,34979260527854463063152,29665913599521821660273,33798056470364287505522,329669314667782332883919672374446363763,2177940749988112413645503076523699211867252,265865153113343558693827989165887198325,265861907927817856972708107699985323128,366885183194182940403309992635133432953,40242836246231618824566134962492538,329669314529122175530332284175172342907,19148843016443869053687161038673021,2482860339852874641898965727622901088752766,40242836246227044068126224663811200,2482865656764946898737733332997615821362307,20339635466199240878074170410315307286008534148,38944692706953794195363376463975557,303082807254476418969193826381229298822,319035490701483669729015770895518110855,40242826342705844305330894300353672,38944762048520955777494148786427019,34401264526974473574346326309704845,41378651200961074887916458428044431,364889393613788043103894225241921655952,36348603698803543262541502466757777,329669233399483760924227053562556224659,7847263242607742227210763747446380634049648053007063192728,329669233399483753692472806723843363994,329669314529122171988503317254758831259,36997412993723310739679069849523357,303082807343622609350298439493091955870,297766625527204496146905902017716163743,36835133924361464179372773106357408,32778473654422589195167448326313121,32454083870705731396463146419360931,40242836263157024138059985339192484,25962722369331634455210688206869669,10142324025361441522929803233072296,38944762048520955777487551448224938,2177940749988112413645503184742046965011628,40242766921583958967374465425052849,359572319579343057671498748664979494066,890309567085451960322302436129245026260893023218158844306902324404,138253991913213185178547718289151759542,20690514160142253587853628279559355,359576863403590100513184078665907541181,13266044748069700975496296356594199588895111232762143151297,17850580627670784019371763130012866,2337482280554747354984036799683,2337496788550026446072191751364,2337496787664582730534133273797,2337496788550134532463248643270,2337502833917084354158994756807,17850580620416196084015860346885320,19554421889920217617165332783928522,19148773691802555110586853605610699,114991852791363937016701158514015605966,319035490404370806155329124538576901327,129613766680392173766259738898721936593,196739779833645886687998519554444137682,4922313169478949761892550808788,1350355423794887020073715765645985611781335,20121814263321703611332048770864348,3054512117051066230817012878683162127471837,18256278336133659118347871094150369,1481023850745009956058883831352976476476642,11062476417750070973776519648463645244236797157,24487535954191061404309993504554132376763602151,19554550621165237809230871253259498,19148654842305228796392688241448172,2562241956133384112615779719929218559170535629218215409398227288511662600760468779675598609944116185690369617003473059111271624447228,329669314667782337606646504786932372733,109485920309891782400688515126428916297719944818475863865136453,19472896056278242406129368826418589,196741971086609866008425444567721481630,16227710442316818661999646230484383,126832664820515998901215938969145791813712481833538495907447217033501507637677513155057060,11010211311915290992844098863248745776579083035247697827238,19960139378827648578792758921860544,1414231471828716012346692091864722481588224200352782992386668847433078554548097887960403293692157713280257898225114161138392436413951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4984274203884163156167773543624862458558075259132773701111034156781531563685050904002173563937388615607390089162828554935304177311233770202522321015705458452694418837795277983829749637738709644781542563829244663830077826797197714690889483270419364831368351398888791423211974821790795969078294751892562558129781778736119912826390816067984227768489121220392459483236444623420285929305979329163225839795375529488507112556193059130348532480541419018193097583927662030098374121930026450301796474124131525614589328695241030122247165995123332644500870299236914128535300163803389740390539199924397862509705087291323531830427988199964661371014829073916003133649172484030689097524762070515589343326992923646377498389295233138026352415831707831958375941344757822275235504336336516736394542945553735145318062396662044411274057717271795718085352725806879910148037583793528086751252559166680867689552747584713643190744094411221078517198183662187684192085915306413193550826569267911738154608721662491333380637795933286793266613874989571370935600188574493571051934759335270677104825018559336602369202723728901812499268608585949611114982862713539355757559612490164066791716631373035200848147823431043718329511009153206869154981315324043896506368597153727223897880992239062956375232666255072925244872189994431702461333391207323094088655585343382192993721380380883452370480521539058891498888944988659115478161538865296354880275720078633761626037594539563602608240874111119552717051450582431888301657718099808600723102735711300023374097629024825063991391342918203260480491116454900598324217666569509564178173527921937675532363122229745412098144167406782973334025778544700989937144771962244811114122494602590218664667121641619711922523942422916662181968480289039363626840710270181642135470559214793666400400875578972145223566382517709542316469842513807043851242664863589099479202579340726554899204316305343324509137607531900285788653115711365880171104443904993620408624219977010847685862902173215148387551471921018736887479548211414710218253602345172366322740840066562077323791984315242605134160451271706419152239486834266016285310397124261469606852119736356457993556315162474869767772063686139716058227910033732573944776018743887007140953200902398882194947020549761031204915465469525643591717664445353023720718009668497856069240008389638241033223933166729582450868718200837065135044083262155530888001464536032938881580207530911794046668405913016921224658885571770658726282189592087693782621319064609676051203236605732479921803025433795903068446965549225725078500984780175572383460961296246514292189078352065571689693068499816427525978817390177687809805887614870406413262084118882636363818612690825565935910479693828278378844093824317095124305129157609940978425392510659060255422842839841082738394993349713182349773815988911806028667637329700236226778202778307788549353882515120164255357857432559259968592714698301555035540854672227194082054013675106641069110448264232517591888452655989708245100989580787099952756602874426480368085475326493264872968352601693602258543640442131236177830684798999860278794049277163643529670356725404179647163812774378223953027064187499585149834997832886990460355120977967053549862556089006583515303644325736253126184717126017867686380915397695964212189001700054825472631251530422192997932963073572156528022760464962062972971561742154675056196733688438031711938535118156294006387809517866126358431511309549510518012478256668240440579163350890908688523050749628828770701504695551121894080686295935895487206353706810344853471284)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [319035490701483668695998192927736698717,20121933163596276451316398278874974,201392078452777630903065320153860839314,186104251986539796595883853342446983066,204720584246881338859006714030102189979,56321701482638481176630752250049516291872101629019388890421429175117780897,1524566032192604377716725484127992072640418,42270324398794924303762783808034723,2941563158437869562961677031333,14767376976243259226904709573679015,204721233283988656893051901059554645928,140912771720077915987149649561845798826,204621648471145757670276976315684636323324413712301,298432375597483970359608953893011691441,2618967302579933246925636511798894069913522,150885228102207156482906656400770439092,170160007765086287672575442036093196214,159524723336574566287133852779850340282,766335470879955213572967627868266910589378822551476157,11181781960418225270807716698149669058383334421810368845761,34401264578959464535507890432219077,18824324472458768444223765541558214,18256278336133068678422324312643528,1679244930395917617550144853392937194804968439681750988,1393934830847366773858646100395923018979280,1393961418003945892970163009980745885784018,282481720757956802662868950435412678613,1393961418003945913521901943429441855789016,126832664776050023848539674028519614003016953857156260103298572000612674219675754290059229,890309566889292531822620927005507137791729292006795555213371086822,12187125976182903069427709680635109462177349756123213305834,1393950783611883977854961485662001073592300,903490676083671526872105001891379645849245758577994903668671485933,319035490404370806155455227527166531566,319035490701483669581604053445543303151,2991094064390740015298436863986,11017804181856420886945881501188947169975572468,1955781342419169688575674636303959106089040782982344961622528655629398492696855510050782418940,5001541331993214099486094759934,108680367075860835000232054448719403840684754480348933676177407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20566096884948576752062269393242096778252867672289151406337352616751666471854954564893535230985369501777570237592998395035923634542862805622742211637035122620948122292219804458312817345322045531571835418790676576563458527919472479977867714045846777105906013404672693964570014581930161503947220836146768045024710289298790514256577417644129267609776745640593251760485644689794472939940620417027975110753376238832326133511884821887671262370441458010965987031067583087978044296401867851909758214007164057093028916279827941865529277705495380670395900557561092363388472975696049981811034223852769286844978943910055847600308731119515798504873438326262280245587215873445916885760157132975735786285465796678301523019358234275962058857129094138064494050817713092418429931888067697838383258761649729737303077156350465456778871970859550363592208180469883361555106179801490374937493266361026488651274041113622155995943565036848186913663351808975783140454744890080289281578809511721038025365202863050354313622197635705630686338997063147719585701044688456715495615452353536878196823371458187444373656976264698061827450618424753927155892169989842833945324158113916178322990577037089166662321994752942313284817294289463253244328641793633451240017326833117265283795581730374344615916444338661649686463708568151053775329750301973250190515196320007759584099191621693279744410901698342840758298719496315847921773393563928804334182928998819208547599075169973406808595037741527492399060040775890919677230560404194360030396696552592204581320054355315119722378732830927654842329157956166161636990092316654699147471816204290175316609587202328095920137417936114417009868232752345023692768245017658605713636021741662857648619524356075577365718293683322131496781423770595722024273633352031040299317150262679046653955240518975727083560651140912772208563545879578100120529748847817957274073080477169122219335083413956009125528974180553675027399018517909001548732615514965315357355632404842463445337879070450612079760497097580048444115875618503199030891997699919404591187336301397966822244744705243120369928484214781046426052723737348401348576013969099497941320377321410098488355580588968629308422413997943678269486325080894377776170552303794908226257936366026629083151625864124959093579969469721192857904349143587270797895729688031026916597320796162417572172899832234818260662127580916239596270718821387023267500496577342067956102858710499609639382514105795611970720886435182859298589381085335807976598496498186317978740170869460748802880424969996972138412685977775267247226886843745578088787706645498578301658890623491251329076577993563849503663579909991886189186681679028406350736475685938992095499577787849608369023256858885567725335322099584325787581653456396230938046190144390870432499311716781351558698485048467564263258988985551647870165938765925895481281792587762093389111625174592952891326280566789450708318059159499100482971006290134421599940670582487264731977720256480492406647093199172)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38946673427941612170411814957094912,520872248905605831055888397276599190698786804893947909,38944762012251409959220845788895245,49475169106621840091412649642356889872819282717800771889298847258850727957,329668746621644807261048249095679481878,1350361405726991632593307064793224102287387,119640661855513133598888466599236900892,140912772126181487123359212096377624793,7347475781191328466432861872230818751589187660861839500650738136750308,673540711101244522128614892945990297896072871477352677,22717804196366732980586530824820967,15482503024420168926823689472032406263530412207796113264946356121894976401883820824808,36348603708474949729382141777058027,329669314529122175530638528949833537772,1393950783611646293367418692644816489650414,1393950783611755228463360477502167948302576,1393950783611824577284814720853102765381874,1393950783611626486326790126560417566791923,1393950783611943398976847183928390371088629,367552312408992277908090785393162164470,186104251976636276576748716322606815482,20122250090754181502035651380156671,1393950783611755229673024166879747115686153,1154366074108122982819860403754206856255814,3451292825472096681547518474980024892219561469405257000313436051708237,51427927413588259894050189672229028860100901342830879029434748,14952948264636215978560519180290876121862013502839718817407126423225918913347607364779642793859499,22717804193944601282332836420131246,14952948264636519535425267103770251710243400449014141670099920645301411106342904434895839222143438,419654085364743494165528605983391865365984961545348714301373913551,11374605196056071865327859544949101806391761365,14952948264636215978560520063781819897459233259347629054660556344519890515879228990881766062529023]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 52611261359515242779546962032545808099355124140862733167914660973360617316855857137374637857389698123063395625646593146926234074591432057836434496129242268676281421088357791295880969742265922405522926703138274021817304319468750304443620759676757604652340400890656816998424114197397114484092461219261472175002930117444563884833743073802806202716554682748726471054538656357756696865852071438342395184111810228505764641979548253621326122524275714105061584784965389190420347601341277782161619308107207856981771018859253676443476499047340274939333173811448150968850526511850398440433951277424411623671905388763601623595353325745276360326076059520150275429761681208054049356461571512697891862256853509787733884819777308314530652901471752862997072344161130528784873345643812605009912765317337267911912279456412344813158938773641530923403512047279223655244789595681057025841744057017977052145340899350564620803053995780254858955241284115094143133193874722329781278921125486195822962963620944701284829956592091675044593723604416708303066762927331406504159270556045063183239483832140169797057168899632889983187054142876782815789538857940163823456624996284823477141495007342062297253341997714555883930640420092476653391576029377133721903244553972324099505578874090673046146841830310125365989335820430283787004823593681154308147327394442391328741503087438075388756078167422476004292048677402905823238057550502069550475125646248347465056530365899155760122635887771116902228920809891276455760820222525907011160105831635715498903947905566953372958987348160046728234682906328878547221913155304029750760404691813214805712484976936371621250327240897998042670911439128502181071522357095877450259507714530087555281149446962346944170569338569197802393503257365683372695896788954204382853804346470649298302748417106630025050000999298073509351139521865443182816239787920846389122781884499013966396804119708540772907570149831974137597809199012228803916938540009386837411026936553348136380828347341690148024041779673336803851554492708805870099508661758404711962718496155783660854873375947801096185577062541089520189150194041550894686920210436576368981947991635703999756561524224269112675238739821436344914527139170294432501022889073743422030703926459029001465983438007984260171395194547298249408359972629020828807346718032511920599880916189423200579881779661931606141304990532316670573278791020648085707868418448361366444187227451356673051949844181064525590888568954351053796511365845195677950682212447484845851528281081282995492362150715512159928852266327333585105319728154517229576072580966913047513854362409030483326501878558300669261069229432390302393659956778375994679364138297875019050338389740434126704531238734231646829411832151691257671740906734266901904449985685099056163661903145259392278492371776872437724530824709280188837297970268461576946381187371760233076973369945184019964105219374760010599973138347342480324880337634174415826789896931391161095857682768316427764994637365332489237484829708545820158)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [335650840421014144417936879519382739467,44867007741490110965006787789560388,15482503024420168926823690677309523193727655500141145032140938964623067151511266105942,20122250090760527272233927831231063,30912491999896868960610888929024602,11419206691770775340738996738584807053420239453,36348603679460730148707435671460479,36348544258338844324355649970379392,1393946129366549720583935413966923155217066,319034922496894649172777626191346113247,319035490642062547843209431309303257841,1889953982473165152200157406253955842716114771459486482537396692063825916311214834,11374735890409134640107701516240325499620727560,15482503024420168657215995277739402286649486491687022777886263862010928970250305248011,15578673360389326224006584719940364,21410103892202435830477389065510532179835853581,334986145461851586930250752179633396494,11476721511386994650651217254039038646866111362757365963537,419653683752832088400871435196748187304536178938419557393197603612,28162508977989067466457170836521431062201933542312854216606188068632369953,25962128094038233149460105430833954,6277823170604035631597923543943517250143491700983243316003,170160738040829984087686595748960672550,20690444787140068586103209282083628,169496123696259909355609207285909920558,169496123805224020255078746654335671088,169496123696251442595227253387154692913,15482503024420168751584036135553247598194814142168513886304937928153530668299952692019,1889953984792178937324599823750421828415296184948948893778619619674846756018953013,381802659683147213285575246333496950266473844217690279511316863804,2177940751367316266693816665352112299318077,20122190606767415188096556566321983,9188854482892488586368430614302386857422822216,616663452104305136211712483018208937270310884189248329,434248497121925801058581738217119947257592752652393701779438993982533346630480,53008863236173787715722197111013086682983869730305293963208125177685089112,688508681012107688587310206087718264628139919804046170,164837902762063390624766486680654945116,421298986461944954295829408595606689293450741219122390860407806820,93179338507510264038892458547333265328335881771883,204715716112049727158698142856815057772,673533403548472718080841923317103129172443521842944884,421297581372115025051523843351337500389718697216688639033261792135,20122448155122922497401251033652118,20121952922279871530287079330159513,93547479432506738987582111596650737309521401191330,1075147476780135128662683781688028497757243316878566053382934669265138712524109931552272449350528950967243,282481639628347409950280159503564086222,230705175093238159015259974607168134869486620797108606134705442428190810741736,1075164974785933392758078761705845438728166142234013199082426075429990656762101419017594689359475275570175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 31363206413708756896222680270368551570305044984661425033629378589685122719049686820621659269411125388643813449261286139197405718794485999021407754137617639313868674423323440568327650634624583537223538086628665059350480283766274401957349189024996655935353225019489705564055126994043923450837751123569380726835395929315692540377246486923214980887747027334348523520950759631631573911603108066974096925011283844945261910805968186729603767630538612095809296469065435647526120258784788677561223743739863485893851189073035017542234946703097730430014829794714474977625907026154075517265527375258489681708024733244069646440008037709415743241545519185064820675303187687755529931467904509026217569260834040269822769083909317165136962644224074560579466238428021298679077415890094240297418609056810441802650888833435970496106878488517257092894870668313896901381216973812175304229691479010500210997019692011635180109587104923606618621469081229188557853870789057854681694205792015230196264744302506458894538541959119318141195392151728067692465694527238261948862590619627625540395824814402888066668824169663046442233495965463175872686767417687318441321730254967709492783837201624110944072519848603158065733947009521509091837159385417247289808037212957585756076810773315091741975423028326652567044261334737562030713249798798754512588923903820674355849584261658496914646136518425439955380064166351544535902426715103968328322559734466790324300285159129665140344822071613951882837674824503340040993250724272839124182865239712774017045048677928502737489623514545448396807087316972832182430944565416979734890455253775556520479663228074737427828414801650021529234311606605757946982559371611607421803860345382016235306321773173013007863476528321258243794612273659462975820539992555321062012837333659143878096858211354049943628014503740519984636057477704097711680452998448374826012909281573809535168459735696305785262944741390136783512888308594746754968178151915924963639638371478654981087475885712439838308409796693986206026736750248171623822016075317517663167459084478687379913611247580848067880813659836567241959075464086484567146503343151130244021463267193656292103446193470339588760693835470299043285165704091674127304543915939214525231434988335536559761859990785852028272683183889239128060101362721931372656731825958025352578317059122685957488896123010922135702447213064602174608488568033339579956073480787292855382813747267341902106336560705230305827466104293818245498544164096544162703978451606323063840697085529301618213306960210093051687103261956680150784011869316979823043647983699437815363212178890354335307151980243540753675484525330714591800000869738050779961278085350402598041643153501453366422519174408532467735523432452975404189268313126093528166349760913987564044592744593980555033017248528268334271543571069047857474689274608955551491287228575138704058471931847551832396742475300727528850855505836952274659706116457782490014794927256014850211816927542523234507218830276447989303519680739932714278400682785933499471389162904343249162980229221891426780769622291587601092716523710840757214162804186529235200452215427088388438008694692604703344685412622539923203254641974977912186)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [329669314529113709507766067627094023170,1306826528704767021759986491676303112281104,5715890496698269593132104288774003241929516122969679994048514968099865,289508385575280556376794921811886176787228980783626659242828732883588501773346,421298987442897753298804830028337704395394459724775053823882927143,34388352111407866846262,45676966701299251781500068820847607351629996104874,28272990842722662504765677555878290154630168184931377691818845629907049689,15543196610438481667761986999404698906873530702079350347585349536910195615035615091949,169495393281917706083164187352264973551,1742405240761402587159875793158565931261205,61956222734884055466294511731324783185989623784878433101717857029233057071,29141923337368409228957295006198803718115308765248438359998919744971322414661342698903,170161305997829789632150689120737566110,573442740187223431451319036936469979430742251056793191506123618018154228822534102924709065817691479350711,19472896004294431820426746929126840,36749247256587628289489,169492878233381225956898933133833412064,38944762048520955777485350545694177,25963316598693233331240442138238442,238730635979722008403618142587819915330591348098575124039149398425374295726420505384820213,238730635979722008403618142587819915330586597950633965189144551330245327524263401885900278,817865786624563945121118372957057879365074083098510594718088830459,169495393252201097854291286669323247101,51427902872702768106846584265237943487150793390120404645420542,2177956704537491609801562783574968341372415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 62075688598488640813210252348854669317177401716178680704251567809945097133669525008769100899614355829489971104971988335329837859223804789246013752287262398796675768346927205551513994503223926046663383303878580982853227219823511575267759006483446108542214035554164805531778903914832225721969063981480484080754614522606978391614397862924381579979007475763986573154840628667507650012629950997525430139059414025441026392064889433509185820520644280755294939231873166327445452278066351381087502760156204199066427535631076255302149020497350303826777155847050376589710005322181702207079938138992738148800399600350343668037869414410438273000541205763291917052079283892269519859178610482260263698529089652381493489935213826855838928913523410612280561602877881641948896248840711268290216444207471964724417327659339467271882447212652963228458840491572670352226013683986027726956505229658726158268256626426326748603416369080653497843025574851092662202609838520000239843662438935300919536113105858929879180389179749763475083691828566560406363609879252524923296088306797973778029836331118043793050930949904143437350041278614378355482051209387232026426743409812270762204286639701674876209000821964642370825955093717903128049485092626464851329127989072308097648116830909680198906307686877509642859404984064368955701861213083285075103726134201171673241008470068905499674458753937699669666725388943303907278136171959272491293797719546247202189349789621341492978975662975611498969529708063944312563476920881634402520808141668566316183595566764052863278760341056128632320449492876411624250224138056483701787843211609725858512461327521665462716597857563446561826294205095832964217083456815773671068211280177275625013178587753998124111076095466616704188052193997826332398172009665737030953686818630618505702027121449582188899580255818924772907291416738786234194562113500671457374599743428549250916522908532745783593097656028042042872181817089418125428715626644783925526437353967515073153224246781701604551771426784150604708882982235374411109850966895516078704146231215001767655572620482097080486043511599419276860917041913610261178724674930412996225431848639928144785171009725720081156370589282553902206926043398552517314101462206584929768494247979625855090793933311658559261477160150445814258093838818410586003733953081021089021919348341627014687320282423132148653041223431850284011721610062535194887095021983652476888938081449662575701457180654874550303935952385612219283606076817427169640515013376566071836891429206121339427809214495093545851249161230366483549328027853875190655284187658505958151925483636186399555095272687510474114499681020293349626795220868528638192064654396120538487480233151084892005881513673476650009920684243127932335068832340219849401982659653213934715838331847444869417985328209877295233937669712569076029092452628095640453624225964296957279925825488803245345378066545955493736879190732589)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [154872262983111804077141192914364046893,709460768663289475738041495536285934441391732812259119,230707273251118794600121339349628722185575483844590451148784121090115467583286,4763827823146768212953573990267,1889953983135759814100489239288685045872233880223100475837473862123705857193647998,1350374033392872391357092582636427460222848,1039013189845401812558769917105413881621302152771495961983104694106433766806808977916622381051,716788044425019664116637923869919666231471205249465495485317903345242280702319349281783645773476271857663]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 623802689396720334318066360962881457655708861782487858615428059689592037565912713459344105740898514768466372826429528786825163411363076689184891242120971484710959021558262511596105384446590589760839370981901773442306972989032555694887213748609939265761128471941991536440288766406935075672745569744630236295462416429533128952463970775239972757668534447504669384015509319486676542377227472129638013592581113337105969941146846026720348973437403224925141118266492668156454180814036122925183907258579066503744683674111049721945103910938723858438835998523042800239004597521836471912331475334298263983210373101673237525050775570938774423267033019327121699813654349201556173738611888882627407996574145747659979404977744606163977903691427367665791833654287338803348923322318789895938670609221508883984015821951128231121130256637789909253697418129407680338723069932362898857647617695910354887184085180620576385351716790972560581768078395701329446865340718405900916732912410172271581676111120354786823093459364647141194333880452585016009525933479173059286827726373669586296721013248894190196580686575747931914216681869331178566610841830171788748003712844091944902217170217838817893291325748348988757380092474798614400617119206027425231759611811607190369383445482332607296616841349476560100590955403509955750276179524200984327512822826936532387362109028084095769168610053816199321466279412177215581208485808115305012618429368823931554320828907067608532665082654191536060393671599991613761446032508218165632631571257575359033300692449060224410820172221423531311545231997756873534802688488752492362002868266712416253748981067897480075482200724122166742529516465697965237097462781946520498632966952981560933711417414777192222949903091581751977023691097209895277054961686581326331775367973890713073163289869772314549771341588306874618013164219237851884490929252061615527012254929205512040847778598479403295929885577215983971315976043842290451266657609279961277862955578456808838021267882173163693143517651714223960905442375848843317896240939380803720420581148050721939096972373125786774177683592627972833049592747602184238240095203594522156764285600705835533740580867436583875177127131088896791721240193585885818953485889123979567691371162517216356153100097010214642008262056146908545449573451080571172862765429435321894395723505999699503186920649607530406707378881844630014851340540252793141969577776614146648531037914138667014192776297711855650383386866292593204121479728293899967735458156827759291205940654823666830431815173667950117655639962555915031314169877662545406382316595922372085920667300219481967437667372175151709886968771971965350484091665647595138080942941184422853704521438733892513901923844799448771570731918577944458791401134564940523993827476212388077526352653550906842288134012718552641283276546456639984267515161119770493614401243480892051050745)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [658243608369340148419805653023389854245082364151501599084957409378,4600125158752581672087476790659074538979311296750975999401835074261871636911668188565758546932251571513554720542792196201,230707273251118794600121321389599539771475472786655966223652050870805209391462,1039013189845401812558217399937025737164174568416287982298833617903861445135325087675468325375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2051094343408887904784747117486011353064625260734829680035082046996236420957363230856439621134264106039557276140984680924699120189480508598514093486785993650370095014023791381554132063631247360282153417871380558957070901516881545427973003170069113242091369821915168819078666185955812047946682647151186393104789913243871872011222869247668021069499651344320578560600910254398524292349500083938626316827566286178573445669140296277851725408506528308351986419966939901226294298992363680376273992547461880969427370242266309541902008298535093996138629925516266390952502947338973368732172955198450488965681068153416946493049432097180704698309024075931187460923456860308049829930854958186616135707356295335787648294685580830852179982425601845725778928755055982593606618323736783446754445795732327844101521290821157711944886784607586556770731430426345003036502991861895205352107728097919163050606442226525174382811991180603412016694351755799128203760112823749007536910929980130208114941889110156116116812308342926196444710591984540341806944668399122812833240737109307835823253887464596200782270861278628819946614605269017885199714411172035827521759823442041195607677379348079114344789104365095157940620120097440657950816955300570030264314343150689893551338090074245346378581380200038685595292686974319839055663537931039259042273770960200013342457442855382610943512225381667846322725248333569177783850346240403065955385091876598097983968395245898501174582082522633948186906359063007780517110752000016376451085247630914958092551519963103359786492133662921684712258772437922565650117266029844975088882870689762596400346326265137102611500150170345938371637730150561198131616675547753866392149032468725303468531471214232641821105994894994602666046188565908288456012936369010195721376818349404657060448357515977193799709000301366910640640608944971322324913809035469346672759653075155900522115063449958930403622927705893179620451720111195460032200094335509444256598915301550022481697382661829726280379618555310029055565748286343245504765367989815195239590320576304638525687703970027439452003354855812221030883409000863240723362071193415497560247482519106442634669590118783118852249686399277184480134443805381386826650137118149173812176001539309837016193841960323702001592899184150508789279462059488096673417716509221202719897393813885946391842161181245642816299637288500905250109153397915909498585925992271939028179255983095985654223281692847493818129713475843525008378639756886351742971800961060473844254646883918433833215886058530347640423851867756766208715895507142795091545920186739120159979081406661093226319213334904104785134923887159292915417733829492143848969091827323878798652756828023976412068955909497870179686662142599411625596854810298896467013268086975105591585212789166842016111776679433906144872079898611978149878207376985)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3437806267307978704205107670727744525768052941025398182371897506898703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 272 s9 8704 (Replay.Compact.unpack 272 8704 56651110505515638684960211227484029124645253941762268064899776410282312987902092248764036418247748811313290875108854446014821261607628892596441452200729908146116284239897870154915258948557351039039838669319499266244550846831757485534288823669624759690026845137092041623895709205030146494344201035095373539060057806916282198679004396655353579614174014246346837575357643371963107186895325168847787055055736807520350285849714447084581292079773412048725839415861816410539551539973226974749263722285242294953012738450820137846812389157062868107315419919944301397392611139564764993013217522706314134692169851368637772051272486537194012448391325016101933961999481960623522201203909403057839986326993281104694418258379321333760946772411031225808277458971177420609978040785135686205238373730546044936814173865107616241160404338211274205474495061854468133879300696265376247374861679536896219788411562823967465101640265077335819785271079102120867932405130502382110817307780214861226899830019151968711165756709324104974234344459076593607401927928897419071246233481069522839646186594325832496467187183680844357475793069413302445386375941271600419916718079914949688112997717274543355425251042535385123664786622939662297172177442896432349462318641957061279172296025090495385813872437825189973952934379134928944643418549820065435408600578062206836511049912017053549388922079224857159248041012916730254634206005226915886987228568030128965885146874969884622403101538741536629605960789332445544236481897945307425045720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278495705208395851716863853491931116834528354443238834184 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8975
  rw [show get s10 8975 = 61514547676923695490278495705208395851716863853491931116834528354443238834184 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278495705208395851716863853491931116834528354443238834184)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278495705208395851716863853491931116834528354443238834184 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278495705208395851716863853491931116834528354443238834184 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b60,b61,b62,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b60 b61 b62 b65 b76 b77 b86 b112 b113 b125 b127
